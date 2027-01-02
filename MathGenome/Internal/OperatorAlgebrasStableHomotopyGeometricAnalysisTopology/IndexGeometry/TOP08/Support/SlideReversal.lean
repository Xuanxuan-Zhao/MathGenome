import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SlideReversal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixDualIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixPairedTrace
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.SlideReversal
open MatrixDualSpec MatrixDualIncidence MatrixPairedTrace
open IndexGeometry.TOP08.Geometry BandSpec JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy
open private gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2
open private sumSwap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixDualIncidence

variable {d n k : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {E : Type} [TopologicalSpace E] {p : E → C.W.X} {M : Space}

theorem middleOrientable (T : TwoLayer C k) (hd : 0 < d) :
    Nonempty (GEO12.Orientation (PairedLowerLinks.Models.space T.middle.toBody hd)) ↔
    Nonempty (DetData.SmoothOrientation T.middle.smooth) := by
  let M := PairedLowerLinks.Models.space T.middle.toBody hd
  constructor
  · rintro ⟨o⟩
    obtain ⟨q,_⟩ := Atlas.orientations M o
    exact ⟨q⟩
  · rintro ⟨q⟩
    exact ⟨Surgery.Rounding.fromIntrinsic (M := M) q⟩

def dual {G : Type} [Group G] (s : ℤˣ) (X : Matrix (Fin n) (Fin n) (RingOf G)) :=
  Matrix.of fun a b => s.val • bar (X b a)

/-- A common minus sign is realized by reversing the upper disk generators,
without moving any disk or changing its lift. -/
theorem negateRows (T : TwoLayer C k) {p : E → C.W.X}
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (h : incidenceAt T p R) :
    incidenceAt T p (-R) := by
  obtain ⟨i,t,e,c,u,z,w,gen,lo,hi,rows⟩ := h
  refine ⟨i,t,e,c,u,z,fun a => -w a,fun a => ⟨(gen a).1,?_⟩,lo,hi,fun a => ?_⟩
  · unfold IsGenerator
    simp only [smul_neg]
    exact (Equiv.neg _).bijective.comp (gen a).2
  · rw [map_neg,map_neg,rows,← Finset.sum_neg_distrib]
    simp only [Matrix.neg_apply,map_neg]
    rfl

theorem normalizeDual (T : TwoLayer C k) {p : E → C.W.X}
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (s : ℤˣ)
    (h : incidenceAt T p (dual s R)) : incidenceAt T p (dual 1 R) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact h
  · have eq : dual 1 R = -dual (-1) R := by
      ext i j : 1
      simp [dual]
    rw [eq]
    exact negateRows T _ h

/-- Retain both families of disk generators and all specified lifts, extending
the lower disks over the handles and through the product strip. -/
theorem sideOfIncidence [ConnectedSpace E] (hp : regularCover p) (T : TwoLayer C k)
    (level : T.middle.X ≃ₜ M) (A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p)))
    (h : incidenceAt T p A) :
    ∃ F : Side T p n M, F.level = level ∧ F.rows A ∧
      ∀ j (r : belt k (d+1-k)) a, T.lower.outgoing.map a = (F.lo j).val.2 r.val →
        p (F.b j r) = T.upper.old (T.intermediate.outgoing.map a) := by
  obtain ⟨lo,hi,e,c,u,z,w,gen,pc,pu,row⟩ := h
  obtain ⟨l,hl,cl⟩ := extendCores hp T lo c pc
  choose b cb pb using fun j => liftBelt hp T (lo j) (l (lo j)) (hl _).1 (hl _).2
  have iso : IsIso (pushH k (intoLocal k)) := by
    have := DiskProduct.diskToLocal ℤ k
    exact (quasiIsoAt_iff_isIso_homologyMap _ (k : ℤ)).mp (by infer_instance :
      QuasiIsoAt (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (intoLocal k)) (k : ℤ))
  let o := fun i => pushH k (intoLocal k) (z (lo.symm i))
  have ho (i) : IsGenerator ℤ (o i) := (gen_iff ℤ (pushH k (intoLocal k)) _).mpr (gen _).1
  refine ⟨⟨lo,hi,l,hl,o,ho,u,pu,w,fun i => (gen i).2,level,b,cb,
    fun j r a ha => (pb j r a ha).2⟩,rfl,⟨e,c,z,cl,?_,row⟩,fun j r a ha => (pb j r a ha).1⟩
  intro j
  refine ⟨(gen j).1,?_⟩
  change _ = o (lo j)
  simp only [o,lo.symm_apply_apply]

section Signs
open PairedSignSpec PairedCrossSigns JointTopology.LocalDegree JointTopology.ChartSignSpec
open scoped Manifold Topology
variable {l : ℕ}

def ChartMatch
    (a : Fin n → Surface k → M) (b : Fin n → Surface l → M)
    (f : Fin n → Fin n → Surface k → JointTopology.HandleData.V k)
    (g : Fin n → Fin n → Surface l → JointTopology.HandleData.V l)
    (w : Fin n → DiskGen k) (o : Fin n → LocalGen k)
    (v : Fin n → DiskGen l) (z : Fin n → LocalGen l) : Prop :=
      ∃ (X : ∀ i j, OrientedCharts (a i) (b j) (f i j) (w i) (o j))
        (Y : ∀ j i, OrientedCharts (b j) (a i) (g j i) (v j) (z i)),
        ∀ i j x y (h : a i x = b j y), (Y j i).ε y ⟨x,h⟩ = (X i j).ε x ⟨y,h.symm⟩

/-- Choose the reverse generators using the very same slots for the two
tangent blocks in both determinant tests. The reverse normal slots are
the forward tangent slots, so no permutation sign remains. -/
theorem sameSigns (hk : 1 ≤ k) (hl : 1 ≤ l) (dim : k+l = M.dim)
    (cl : ClosedSpace M) (O : GEO12.Orientation M)
    (a : Fin n → Surface k → M) (b : Fin n → Surface l → M)
    (f : Fin n → Fin n → Surface k → JointTopology.HandleData.V k)
    (g : Fin n → Fin n → Surface l → JointTopology.HandleData.V l)
    (P : ∀ i, Normal (a i) l) (Q : ∀ j, Normal (b j) k)
    (span : ∀ i j x y, a i x = b j y →
      LinearMap.range (deriv (a i) x).toLinearMap ⊔
        LinearMap.range (deriv (b j) y).toLinearMap = ⊤)
    (hf : ∀ i j x y, a i x = b j y → f i j =ᶠ[𝓝 x] (Q j).proj ∘ a i)
    (hg : ∀ j i y x, b j y = a i x → g j i =ᶠ[𝓝 y] (P i).proj ∘ b j)
    (w : Fin n → DiskGen k) (o : Fin n → LocalGen k)
    (hw : ∀ i, IsGenerator ℤ (w i)) (ho : ∀ j, IsGenerator ℤ (o j)) :
    ∃ (v : Fin n → DiskGen l) (z : Fin n → LocalGen l),
      (∀ j, IsGenerator ℤ (v j)) ∧ (∀ i, IsGenerator ℤ (z i)) ∧
      ChartMatch a b f g w o v z := by
  let slots : Fin k ⊕ Fin l ≃ Fin M.dim := finSumFinEquiv.trans (finCongr dim)
  let rev := (Equiv.sumComm (Fin l) (Fin k)).trans slots
  choose t ht using fun j => signedOfGenerator (BeltCount.standard k) (ho j)
  choose v hv cv using fun j => reverseDisk uniformComparison hl hk cl (Q j) O slots (t j)
  choose u cu using fun i => uniformComparison hk hl cl (P i) O rev (w i) (hw i)
  choose z hz gz using fun i =>
    (LocalDegree.generator ℤ l (V l) 0 (BeltCount.standard l) (u i)).exists
  choose c hc pc using fun i => positiveAtlas (P i) hk (w i) (hw i)
  choose e he pe using fun j => positiveAtlas (Q j) hl (v j) (hv j)
  choose X _ sx using fun i j =>
    readCharts (Q j) (span i j) (hf i j) (c i) (hc i) (pc i) (t j) (ht j)
  choose Y _ sy using fun j i =>
    readCharts (P i) (fun y x h => (sup_comm _ _).trans (span i j x y h.symm))
      (hg j i) (e j) (he j) (pe j) (u i) (hz i)
  refine ⟨v,z,hv,gz,X,Y,?_⟩
  intro i j x y h
  let L := mfderiv 𝓘(ℝ,V k) M.model (a i ∘ (c i x).e) 0
  let R := mfderiv 𝓘(ℝ,V l) M.model (b j ∘ (e j y).e) 0
  have top : LinearMap.range L.toLinearMap ⊔ LinearMap.range R.toLinearMap = ⊤ := by
    unfold L R
    rw [(hc i x).2.1,(he j y).2.1,span i j x y h]
  obtain ⟨r,ra,rb⟩ := joinedFrame (x := a i x) slots L.toLinearMap R.toLinearMap top
  obtain ⟨D,_⟩ := JointTopology.Singular.ordinary_les.{0,0,0} ℤ ℤ
  obtain ⟨S,es,hs⟩ := sx i j x y h
  obtain ⟨T,et,ht'⟩ := sy j i y x h.symm
  have s := cv j y (e j y) (he j y) (D _) 1 (pe j _ y) r S rb
    (fun m => (hs _).trans (congrArg (mfderiv M.model 𝓘(ℝ,V k) (Q j).proj (b j y)) (ra m).symm))
  have t' := cu i x (c i x) (hc i x) (D _) 1 (pc i _ x) r T ra
    (fun m => (ht' _).trans (congrArg (mfderiv M.model 𝓘(ℝ,V l) (P i).proj (a i x)) (rb m).symm))
  rw [one_mul] at s t'
  apply Units.ext
  apply Int.cast_injective (α := ℝ)
  rw [es,et,t',s]
  exact congrArg (fun p : M => O.sign p r) h
end Signs

variable {l : ℕ} {T : TwoLayer C k} {U : TwoLayer (DualData.turn C) l}
open PairedSignSpec
open scoped Topology

/-- Geometric data on the two cuts, independent of the covering and
of all choices of generators. -/
structure Cuts (T : TwoLayer C k) (U : TwoLayer (DualData.turn C) l)
    (M : Space) (level : T.middle.X ≃ₜ M)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper}) where
  back : U.middle.X ≃ₜ M
  low : Fin n ≃ {m // m ∈ U.lower.marks}
  high : Fin n ≃ {m // m ∈ blocks U.upper}
  ab : Fin n → Surface k ≃ₜ belt l (d+1-l)
  ba : Fin n → Surface l ≃ₜ belt k (d+1-k)
  faceA : ∀ i x, U.lower.outgoing.map (back.symm (level (PairedUpperSpec.att (hi i).val.1 x))) =
    (low i).val.2 (ab i x).val
  faceB : ∀ j y, T.lower.outgoing.map (level.symm (back (PairedUpperSpec.att (high j).val.1 y))) =
    (lo j).val.2 (ba j y).val
  track : C(M × unitInterval,C.W.X)
  start : ∀ x, track (x,0) = T.upper.old (T.intermediate.outgoing.map (level.symm x))
  finish : ∀ x, track (x,1) = U.upper.old (U.intermediate.outgoing.map (back.symm x))
  f : Fin n → Fin n → Surface k → V k
  g : Fin n → Fin n → Surface l → V l
  nf : ∀ i j x r, T.lower.outgoing.map (PairedUpperSpec.att (hi i).val.1 x) =
    (lo j).val.2 r → f i j x = r.1.val
  ng : ∀ j i y r, U.lower.outgoing.map (PairedUpperSpec.att (high j).val.1 y) =
    (low i).val.2 r → g j i y = r.1.val
  P : ∀ i, Normal (level ∘ PairedUpperSpec.att (hi i).val.1) l
  Q : ∀ j, Normal (back ∘ PairedUpperSpec.att (high j).val.1) k
  span : ∀ i j x y, level (PairedUpperSpec.att (hi i).val.1 x) =
      back (PairedUpperSpec.att (high j).val.1 y) →
    LinearMap.range (deriv (level ∘ PairedUpperSpec.att (hi i).val.1) x).toLinearMap ⊔
      LinearMap.range (deriv (back ∘ PairedUpperSpec.att (high j).val.1) y).toLinearMap = ⊤
  hf : ∀ i j x y, level (PairedUpperSpec.att (hi i).val.1 x) =
    back (PairedUpperSpec.att (high j).val.1 y) →
    f i j =ᶠ[𝓝 x] (Q j).proj ∘ level ∘ PairedUpperSpec.att (hi i).val.1
  hg : ∀ j i y x, back (PairedUpperSpec.att (high j).val.1 y) =
    level (PairedUpperSpec.att (hi i).val.1 x) →
    g j i =ᶠ[𝓝 y] (P i).proj ∘ back ∘ PairedUpperSpec.att (high j).val.1

theorem align [ConnectedSpace E] (hp : regularCover p) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (F : Side T p n M) (Z : Cuts T U M F.level F.lo F.hi)
    (proj : ∀ j (r : belt k (d+1-k)) x, T.lower.outgoing.map x = (F.lo j).val.2 r.val →
      p (F.b j r) = T.upper.old (T.intermediate.outgoing.map x))
    (v : Fin n → DiskGen l) (z : Fin n → LocalGen l)
    (hv : ∀ j, IsGenerator ℤ (v j)) (hz : ∀ i, IsGenerator ℤ (z i)) :
    ∃ B : Side U p n M, B.lo = Z.low ∧ B.hi = Z.high ∧ B.level = Z.back ∧
      (∀ i, B.o (B.lo i) = z i) ∧ B.w = v ∧
      ∀ i j x y, F.level (F.att i x) = Z.back (PairedUpperSpec.att (Z.high j).val.1 y) →
        ∀ u : deckGroup p, F.liftA i x = u.val (F.b j (Z.ba j y)) →
          B.liftA j y = (u⁻¹).val (B.b i (Z.ab i x)) := by
  obtain ⟨low,_⟩ := Handles.stages (C := DualData.turn C) U hp
  obtain ⟨m,hm⟩ := low.2.1
  obtain ⟨b,_,pb,h⟩ := sideLifts (C := DualData.turn C) (p := p) hp U hl
    Z.low Z.high Z.back m hm (fun i => z (Z.low.symm i)) (fun _ => hz _) v hv
  let a (i) := F.level ∘ F.att i
  let b' (j) := Z.back ∘ PairedUpperSpec.att (Z.high j).val.1
  have ca (i) : Continuous (a i) := (Z.P i).emb.continuous
  have cb (j) : Continuous (b' j) := (Z.Q j).emb.continuous
  have startA (i x) : p (F.liftA i x) = Z.track (a i x,0) := by
    rw [Z.start,show a i x = F.level (F.att i x) from rfl,F.level.symm_apply_apply]
    exact Incidence.intersectionMatrix.2.1 T (F.hi i) (F.u i) (F.pu i) x
  have startB (j y) : p (F.b j (Z.ba j y)) = Z.track (b' j y,0) := by
    rw [Z.start,proj j _ _ (Z.faceB j y)]
    rfl
  choose A ha using fun i => HCover.homotopyLifting E C.W.X (Surface k) p hp.1
    ⟨fun z => Z.track (a i z.1,z.2),Z.track.continuous.comp
      (((ca i).comp continuous_fst).prodMk continuous_snd)⟩
    ⟨F.liftA i,continuous_subtype_val.comp ((F.u i).map.hom.continuous.comp continuous_subtype_val)⟩
    (startA i)
  choose D hd using fun j => HCover.homotopyLifting E C.W.X (Surface l) p hp.1
    ⟨fun z => Z.track (b' j z.1,z.2),Z.track.continuous.comp
      (((cb j).comp continuous_fst).prodMk continuous_snd)⟩
    ⟨F.b j ∘ Z.ba j,(F.hb j).comp (Z.ba j).continuous⟩ (startB j)
  have pa (i x s) : p (A i (x,s)) = Z.track (a i x,s) := (ha i).1.1 _
  have pd (j y s) : p (D j (y,s)) = Z.track (b' j y,s) := (hd j).1.1 _
  obtain ⟨B,bl,bh,be,_,bo,bw,bb,ba⟩ := h (fun j y => D j (y,1))
    (fun j => (D j).continuous.comp (continuous_id.prodMk continuous_const)) (by
      intro j y
      rw [pd,Z.finish,show b' j y = Z.back _ from rfl,Z.back.symm_apply_apply]
      rfl)
  have lift (i x) : p (B.b i (Z.ab i x)) = p (A i (x,1)) := by
    rw [bb,pb i _ _ (Z.faceA i x),pa,Z.finish]
    rfl
  obtain ⟨g,hg⟩ := alignLower (C := DualData.turn C) (p := p) hp B hk Z.ab
    (fun i x => A i (x,1)) (fun i => (A i).continuous.comp (continuous_id.prodMk continuous_const)) lift
  refine ⟨translateLower B g,bl,bh,be,?_,bw,?_⟩
  · intro i
    change B.o (B.lo i) = _
    simp only [bo,bl,Z.low.symm_apply_apply]
  intro i j x y hit u eq
  change a i x = b' j y at hit
  have paths : p ∘ (fun s => A i (x,s)) = p ∘ (fun s => u.val (D j (y,s))) := by
    funext s
    change p (A i (x,s)) = p (u.val (D j (y,s)))
    rw [u.property,pa,pd,hit]
  have same := (P202.Topology.covering_to_library hp.1).eq_of_comp_eq
    ((A i).continuous.comp (continuous_const.prodMk continuous_id))
    (u.val.continuous.comp ((D j).continuous.comp (continuous_const.prodMk continuous_id)))
    paths 0 (by
      change A i (x,0) = u.val (D j (y,0))
      rw [(ha i).1.2,(hd j).1.2]
      exact eq)
  rw [hg]
  change B.liftA j y = _
  rw [ba]
  exact (Bands.reversal.1 p u _ _).mp (congrFun same 1)

theorem countOpposite (F : Side T p n M) (B : Side U p n M) (i j : Fin n)
    (X : Cross F i j) (Y : Cross B j i)
    (ab : Surface k ≃ₜ belt l (d+1-l)) (ba : Surface l ≃ₜ belt k (d+1-k))
    (fa : ∀ x, U.lower.outgoing.map (B.level.symm (F.level (F.att i x))) =
      (B.lo i).val.2 (ab x).val)
    (fb : ∀ y, T.lower.outgoing.map (F.level.symm (B.level (B.att j y))) =
      (F.lo j).val.2 (ba y).val)
    (lift : ∀ x y, F.level (F.att i x) = B.level (B.att j y) →
      ∀ u : deckGroup p, F.liftA i x = u.val (F.b j (ba y)) →
        B.liftA j y = (u⁻¹).val (B.b i (ab x)))
    (injA : Function.Injective (F.level ∘ F.att i))
    (injB : Function.Injective (B.level ∘ B.att j))
    (sign : ∀ (x : F.pts i j) (y : B.pts j i), F.level (F.att i x.val) = B.level (B.att j y.val) →
      Y.ε y = X.ε x) : count Y = (1 : ℤˣ).val • bar (count X) := by
  have a (x : F.pts i j) : ∃ y : B.pts j i, F.level (F.att i x.val) = B.level (B.att j y.val) := by
    obtain ⟨y,h⟩ := hitRange F i j (B.level ∘ B.att j) ba fb x
    change B.level (B.att j y) = F.level (F.att i x.val) at h
    have e := fa x.val
    rw [← h,B.level.symm_apply_apply] at e
    exact ⟨⟨y,_,(ab x.val).property,e.symm⟩,h.symm⟩
  choose f hf using a
  have bij : Function.Bijective f := by
    constructor
    · intro x x' e
      apply Subtype.ext
      apply injA
      simp only [Function.comp_apply,hf x,hf x',e]
    · intro y
      obtain ⟨x,h⟩ := hitRange B j i (F.level ∘ F.att i) ab fa y
      change F.level (F.att i x) = B.level (B.att j y.val) at h
      have e := fb y.val
      rw [← h,F.level.symm_apply_apply] at e
      let t : F.pts i j := ⟨x,_,(ba y.val).property,e.symm⟩
      exact ⟨t,Subtype.ext (injB ((hf t).symm.trans h))⟩
  let := X.fin.fintype
  let := Y.fin.fintype
  refine sumSwap (Equiv.ofBijective f bij) X.label Y.label X.ε Y.ε 1 ?_ ?_
  · intro x
    change Y.label (f x) = _
    have a' := fa x.val
    have b' := fb (f x).val
    rw [hf x,B.level.symm_apply_apply] at a'
    rw [← hf x,F.level.symm_apply_apply] at b'
    symm
    apply (Y.sheet _ _).mp
    rw [← Y.unique _ _ a']
    apply lift _ _ (hf x)
    rw [X.unique _ _ b']
    exact (X.sheet x _).mpr rfl
  · intro x
    rw [one_mul]
    exact sign x _ (hf x)

set_option maxHeartbeats 3600000 in
theorem compareCuts [ConnectedSpace E] (hp : regularCover p)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (dim : k+l = M.dim)
    (cl : ClosedSpace M) (O : GEO12.Orientation M)
    (F : Side T p n M) (Z : Cuts T U M F.level F.lo F.hi)
    (proj : ∀ j (r : belt k (d+1-k)) x, T.lower.outgoing.map x = (F.lo j).val.2 r.val →
      p (F.b j r) = T.upper.old (T.intermediate.outgoing.map x))
    (A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (rows : F.rows A) :
    incidenceAt U p (dual 1 A) := by
  obtain ⟨v,z,hv,hz,charts⟩ := sameSigns hk hl dim cl O (fun i => F.level ∘ F.att i)
    (fun j => Z.back ∘ PairedUpperSpec.att (Z.high j).val.1) Z.f Z.g Z.P Z.Q Z.span Z.hf Z.hg
    F.w (fun j => F.o (F.lo j)) F.hw (fun _ => F.ho _)
  obtain ⟨B,bl,bh,be,bo,bw,lift⟩ := align hp hk hl F Z proj v z hv hz
  have att : (fun j => Z.back ∘ PairedUpperSpec.att (Z.high j).val.1) =
      (fun j => B.level ∘ B.att j) := by
    unfold Side.att
    rw [bh,be]
    rfl
  have inj (j) : Function.Injective (B.level ∘ B.att j) := by
    rw [← show Z.back ∘ PairedUpperSpec.att (Z.high j).val.1 = B.level ∘ B.att j from congrFun att j]
    exact (Z.Q j).emb.injective
  have fa (i x) : U.lower.outgoing.map (B.level.symm (F.level (F.att i x))) =
      (B.lo i).val.2 (Z.ab i x).val := by rw [bl,be]; exact Z.faceA i x
  have fb (j y) : T.lower.outgoing.map (F.level.symm (B.level (B.att j y))) =
      (F.lo j).val.2 (Z.ba j y).val := by
    unfold Side.att
    rw [bh,be]
    exact Z.faceB j y
  have ng (j i y r) : U.lower.outgoing.map (B.att j y) = (B.lo i).val.2 r → Z.g j i y = r.1.val := by
    unfold Side.att
    rw [bh,bl]
    exact Z.ng j i y r
  rw [att,← bw,← funext bo] at charts
  obtain ⟨X,Y,sign⟩ := charts
  let front (i j) := crossAt hp hk F i j (B.level ∘ B.att j) (Z.ba j) (fb j)
    (Z.f i j) (Z.nf i j) (X i j)
  let back (j i) := crossAt (C := DualData.turn C) (p := p) hp hl B j i
    (F.level ∘ F.att i) (Z.ab i) (fa i) (Z.g j i) (ng j i) (Y j i)
  have eq := (calculation hp hk F front).2 A rows
  have backRows := (calculation (C := DualData.turn C) (p := p) hp hl B back).1
  rw [eq]
  convert backRows using 1
  apply Matrix.ext
  intro j i
  exact (countOpposite F B i j (front i j) (back j i) (Z.ab i) (Z.ba j) (fa i) (fb j)
    (fun x y e => lift i j x y (e.trans (congrFun (congrFun att j) y).symm)) (Z.P i).emb.injective (inj j) (fun x y h => sign i j x.val y.val h)).symm

open PairedUpperSpec PairedUpperGlue

/-- On the original middle manifold, require the disk coordinates of the
two opposite walls and regularity only in the forward direction. -/
structure Opposite (T : TwoLayer C k) (U : TwoLayer (DualData.turn C) l) (sum : k+l=d)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper}) where
  back : U.middle.X ≃ₜ T.middle.X
  smooth : ∀ z, matchesAt (charts U.middle.smooth) (charts T.middle.smooth) back z
  low : Fin n ≃ {m // m ∈ U.lower.marks}
  high : Fin n ≃ {m // m ∈ blocks U.upper}
  wallA : ∀ i z, U.lower.outgoing.map (back.symm ((hi i).val.1.a z)) =
    (low i).val.2 (free (sphereCast (by omega) z.1,diskCast (by omega) z.2))
  wallB : ∀ j z, T.lower.outgoing.map (back ((high j).val.1.a z)) =
    (lo j).val.2 (free (sphereCast (by omega) z.1,diskCast (by omega) z.2))
  track : C(T.middle.X × unitInterval,C.W.X)
  start : ∀ x, track (x,0) = T.upper.old (T.intermediate.outgoing.map x)
  finish : ∀ x, track (x,1) = U.upper.old (U.intermediate.outgoing.map (back.symm x))

structure Walls (T : TwoLayer C k) (U : TwoLayer (DualData.turn C) l) (sum : k+l=d)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper})
    extends Opposite T U sum lo hi where
  R : Fin n → T.middle.X → V k
  read : ∀ j x r, T.lower.outgoing.map x = (lo j).val.2 r → R j x = r.1.val
  reg : ∀ i j x, T.lower.outgoing.map (att (hi i).val.1 x) ∈ (lo j).val.2 '' belt k (d+1-k) →
    regularAt x (R j ∘ att (hi i).val.1)

open PairedLowerLinks.Models

theorem cutsOfWalls (hd : 0 < d) (hk : 1 ≤ k) (hl : 1 ≤ l) (sum : k+l=d)
    {lo : Fin n ≃ {m // m ∈ T.lower.marks}} {hi : Fin n ≃ {m // m ∈ blocks T.upper}}
    (W : Walls T U sum lo hi) :
    Nonempty (Cuts T U (space T.middle.toBody hd) (Homeomorph.refl _) lo hi) := by
  obtain ⟨S,readS⟩ := readout U.lower W.low
  have ha : k+1 = d+1-l := by omega
  have hb : l+1 = d+1-k := by omega
  have ea : d-k = l := by omega
  have eb : d-l = k := by omega
  have fa (i) := beltAtCut ha ea (hi i).val.1 W.back.symm
    (G := U.lower.outgoing) (W.low i).val.2 (W.wallA i)
  have fb (j) := beltAtCut hb eb (W.high j).val.1 W.back
    (G := T.lower.outgoing) (lo j).val.2 (W.wallB j)
  let M := space T.middle.toBody hd
  let e : T.middle.X ≃ₜ M := Homeomorph.refl _
  let b : U.middle.X ≃ₜ M := W.back
  have cl := PairedLowerLinks.Models.closed T.middle hd
  choose P pp using fun i => normalOfLevel cl rfl e (fun _ _ _ _ _ _ => Iff.rfl)
    (hi i).val.1 ea hl (S i ∘ W.back.symm) (fun z => readS i _ _ (W.wallA i z))
  choose Q pq using fun j => normalOfLevel cl rfl b W.smooth (W.high j).val.1 eb hk
    (W.R j) (fun z => W.read j _ _ (W.wallB j z))
  refine ⟨⟨b,W.low,W.high,fun _ => beltMap _ ha,fun _ => beltMap _ hb,fa,fb,W.track,W.start,W.finish,
    fun i j => W.R j ∘ att (hi i).val.1,fun j i => S i ∘ att (W.high j).val.1,
    fun _ j _ _ h => W.read j _ _ h,fun _ i _ _ h => readS i _ _ h,P,Q,?_,?_,?_⟩⟩
  · intro i j x y h
    apply PairedUpperGlue.span (P i) (Q j) h
    rw [pq]
    apply W.reg
    have hit : att (hi i).val.1 x = W.back (att (W.high j).val.1 y) := h
    exact ⟨_,(beltMap _ hb y).property,(fb j y).symm.trans (congrArg T.lower.outgoing.map hit.symm)⟩
  · intro i j x y _
    rw [pq]
    exact Filter.Eventually.of_forall fun _ => rfl
  · intro j i y x _
    rw [pp]
    exact Filter.Eventually.of_forall fun z => congrArg (S i) (W.back.symm_apply_apply _).symm

def Regular (T : TwoLayer C k)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper}) : Prop :=
  ∃ R : Fin n → T.middle.X → V k,
    (∀ j x r, T.lower.outgoing.map x = (lo j).val.2 r → R j x = r.1.val) ∧
    ∀ i j x, T.lower.outgoing.map (att (hi i).val.1 x) ∈ (lo j).val.2 '' belt k (d+1-k) →
      regularAt x (R j ∘ att (hi i).val.1)

theorem reverseOfWalls [ConnectedSpace E] (hp : regularCover p)
    (hd : 0 < d) (hk : 1 ≤ k) (hl : 1 ≤ l) (sum : k+l=d)
    (O : Nonempty (DetData.SmoothOrientation T.middle.smooth))
    (F : Side T p n (space T.middle.toBody hd)) (el : F.level = Homeomorph.refl _)
    (W : Walls T U sum F.lo F.hi)
    (proj : ∀ j (r : belt k (d+1-k)) x, T.lower.outgoing.map x = (F.lo j).val.2 r.val →
      p (F.b j r) = T.upper.old (T.intermediate.outgoing.map x))
    (A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (rows : F.rows A) :
    incidenceAt U p (dual 1 A) := by
  obtain ⟨o⟩ := (middleOrientable T hd).mpr O
  have cut : Nonempty (Cuts T U (space T.middle.toBody hd) F.level F.lo F.hi) := by
    rw [el]
    exact cutsOfWalls hd hk hl sum W
  exact compareCuts hp hk hl sum (PairedLowerLinks.Models.closed T.middle hd) o F
    cut.some proj A rows

namespace Position
open JointTopology.ReorderData.Lower Topology Filter
open private cut cutSmooth slide slide_apply slideProduct from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLevelIsotopy
open private convertCollar from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar

/-- Extend a motion supported on an open chart, continuously in time. -/
theorem patch {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (j : X → Y) (hj : IsOpenEmbedding j) (H : C(unitInterval × X,X))
    {K : Set X} (cp : IsCompact K) (fix : ∀ t x, x ∉ K → H (t,x) = x) :
    ∃ G : C(unitInterval × Y,Y), (∀ t x, G (t,j x) = j (H (t,x))) ∧
      ∀ t y, y ∉ range j → G (t,y) = y := by
  classical
  let G : unitInterval × Y → Y := fun p =>
    if h : p.2 ∈ range j then j (H (p.1,h.choose)) else p.2
  have onJ (t x) : G (t,j x) = j (H (t,x)) := by
    unfold G
    rw [dite_eq_left (mem_range_self x)]
    exact congrArg (fun z => j (H (t,z))) (hj.injective (mem_range_self (f := j) x).choose_spec)
  have off (t y) (h : y ∉ range j) : G (t,y) = y := dite_eq_right h
  refine ⟨⟨G,continuous_iff_continuousAt.mpr ?_⟩,onJ,off⟩
  rintro ⟨t,y⟩
  by_cases hit : y ∈ range j
  · obtain ⟨x,rfl⟩ := hit
    let u : unitInterval × X → unitInterval × Y := Prod.map id j
    have hu : IsOpenEmbedding u := IsOpenEmbedding.id.prodMap hj
    have eq : G ∘ u = j ∘ H := funext fun p => onJ p.1 p.2
    change Tendsto G (𝓝 (u (t,x))) (𝓝 (G (u (t,x))))
    rw [← hu.map_nhds_eq,tendsto_map'_iff,eq,show G (u (t,x)) = j (H (t,x)) from onJ t x]
    exact (hj.continuous.comp H.continuous).continuousAt
  · apply continuousAt_snd.congr
    have hy : y ∉ j '' K := fun h => hit (image_subset_range _ _ h)
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((cp.image hj.continuous).isClosed.isOpen_compl.mem_nhds hy)] with p hp
    obtain ⟨s,z⟩ := p
    by_cases h : z ∈ range j
    · obtain ⟨x,rfl⟩ := h
      exact ((onJ s x).trans (congrArg j (fix s x (fun hx => hp ⟨x,hx,rfl⟩)))).symm
    exact (off s z h).symm

theorem extend (C : Cobordism L N) (φ : LevelPath N) :
    ∃ t : C.W.X ≃ₜ C.W.X, IsDiffeomorphism C.W.smooth C.W.smooth t.symm ∧
      (∀ x, t (C.outgoing.map x) = C.outgoing.map (φ.act 1 x)) ∧
      (∀ x, t.symm (C.incoming.map x) = C.incoming.map x) ∧
      ∃ H : C(unitInterval × C.W.X,C.W.X), (∀ x, H (0,x) = x) ∧ ∀ x, H (1,x) = t.symm x := by
  let G := C.outgoing
  let := N.closed.1
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨c⟩ := DCollar.allDimensions C.W
  obtain ⟨J,hw,_⟩ := DCollar.restrict (convertCollar c G.induced) N.toBody
    G.incl G.embedding G.components.isOpen
  change J.width = 1 at hw
  let D := Ico (0 : ℝ) J.width
  let r : Icc (0 : ℝ) (1/2) → D := fun s => ⟨s.val,s.property.1,s.property.2.trans_lt (by rw [hw]; norm_num)⟩
  have cr : Continuous r := continuous_subtype_val.subtype_mk _
  have cp := (isCompact_univ : IsCompact (univ : Set N.X)).prod (isCompact_range cr)
  have zero (p : N.X × D) (h : p ∉ univ ×ˢ range r) : cut p.2.val = 0 := by
    have gt : 1/2 < p.2.val := lt_of_not_ge fun le =>
      h ⟨mem_univ _,⟨⟨p.2.val,p.2.property.1,le⟩,rfl⟩⟩
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  let A : C(unitInterval × (N.X × D), N.X × D) :=
    ⟨fun p => (φ.act (p.1.val * cut p.2.2.val) p.2.1,p.2.2),by
      have h := cutSmooth.continuous
      exact ((pathContinuous φ).comp (show Continuous
        (fun p : unitInterval × (N.X × D) => (p.1.val * cut p.2.2.val,p.2.1)) by fun_prop)).prodMk
          continuous_snd.snd⟩
  have evalA (s x) : A (s,x) = (φ.act (s.val * cut x.2.val) x.1,x.2) := rfl
  obtain ⟨B,onJ,off⟩ := patch J.j J.product.1 A cp (by
    intro u x hx
    rw [evalA, zero x hx,mul_zero,φ.zero]; rfl)
  obtain ⟨t,ht,mv,still⟩ := extendMotion (chartGerms C.W) J.product (slide φ J.width)
    (slideProduct φ J.width) cp (by
      intro p hp
      rw [slide_apply,zero p hp,φ.zero]
      rfl)
  have inv : ∀ x, matchesAt (charts C.W.smooth) (charts C.W.smooth) t.symm x := by
    intro x n s f z _
    have h := ht.2 _ n s (t.symm ∘ f) z rfl
    rw [show t ∘ t.symm ∘ f = f from funext fun y => t.apply_symm_apply _] at h
    exact h.symm
  refine ⟨t,⟨DGlue.smoothOfMatches t.symm.continuous inv,t,
    DGlue.smoothOfMatches t.continuous ht.2,t.apply_symm_apply,t.symm_apply_apply⟩,?_,?_,?_⟩
  · intro x
    change t (G.map x) = G.map _
    have base (y) : J.j (y,⟨0,le_rfl,J.pos⟩) = G.map y := J.base y
    rw [← base,mv,slide_apply]
    have eq : cut 0 = 1 := by simp [cut,Real.smoothTransition.one]
    exact (congrArg (fun u => J.j (φ.act u x,⟨0,le_rfl,J.pos⟩)) eq).trans (base _)
  · intro x
    apply t.symm_apply_eq.mpr
    symm
    apply still
    rintro ⟨⟨y,s⟩,e⟩
    have h : s.val = 0 := (J.inward _).mp (by rw [e]; exact (C.incoming.incl x).property)
    have eq : s = ⟨0,le_rfl,J.pos⟩ := Subtype.ext h
    subst s
    exact Set.disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext ((J.base y).symm.trans e)⟩
  · refine ⟨⟨fun p => B (unitInterval.symm p.1,t.symm p.2),by fun_prop⟩,?_,?_⟩
    · intro x
      change B (unitInterval.symm 0,t.symm x) = x
      rw [unitInterval.symm_zero,← t.apply_symm_apply x]
      rw [t.symm_apply_apply]
      by_cases h : t.symm x ∈ range J.j
      · obtain ⟨p,hp⟩ := h
        rw [← hp,onJ,mv,slide_apply]
        rw [evalA,show (1 : unitInterval).val = 1 from rfl,one_mul]
      exact (off _ _ h).trans (still _ h).symm
    · intro x
      change B (unitInterval.symm 1,t.symm x) = _
      rw [unitInterval.symm_one]
      by_cases h : t.symm x ∈ range J.j
      · obtain ⟨p,hp⟩ := h
        rw [← hp,onJ]
        rw [evalA,show (0 : unitInterval).val = 0 from rfl,zero_mul,φ.zero]; rfl
      exact off _ _ h

variable {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y N} {q : ℕ}

def shift (φ : LevelPath L) (m : Mark L Y k q) : Mark L Y k q :=
  (moved φ m.1,m.2)

theorem shiftInj (φ : LevelPath L) : Function.Injective (shift (Y := Y) (k := k) (q := q) φ) := by
  intro a b h
  refine Prod.ext (PairedUpperGlue.BatchPair.framingEq _ _ ?_) (show (shift φ a).2 = (shift φ b).2 from congrArg Prod.snd h)
  exact funext fun z => Handles.Position.actInjective φ 1
    (congrArg (fun m : Mark L Y k q => m.1.a z) h)

theorem shiftBatch (φ : LevelPath L) (t : W.X ≃ₜ W.X)
    (ht : IsDiffeomorphism W.smooth W.smooth t.symm)
    (onF : ∀ x, t (F.map x) = F.map (φ.act 1 x))
    {f ms} (P : Batch F k q G f ms) :
    Nonempty (Batch F k q G (f ∘ t.symm) (ms.map (shift φ))) := by
  have sur : Function.Surjective (φ.act 1) := by
    intro x
    obtain ⟨⟨s,y⟩,e⟩ := φ.track.surjective (1,x)
    rw [φ.eval] at e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    exact ⟨y,h⟩
  induction P with
  | start G f hf eq =>
    refine ⟨.start G _ (composeDiffeo (W := W) (Y := W) ht hf) (eq.trans ?_)⟩
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨φ.act 1 x,by simp only [Function.comp_apply,← onF,t.symm_apply_apply]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := sur x
      exact ⟨z,by simp only [Function.comp_apply,← onF,t.symm_apply_apply]⟩
  | @add X M H f ms prev Y N G a b step tr apart loc ih =>
    have eq : (ms.map (fun m => (m.1,step.glue.old ∘ m.2))).map (shift (Y := Y) φ) =
        (ms.map (shift φ)).map (fun m => (m.1,step.glue.old ∘ m.2)) := by rw [List.map_map,List.map_map]; rfl
    rw [List.map_cons,eq]
    refine ⟨.add ih.some (moved φ a) b step ?_ ?_ ?_⟩
    · funext z
      rw [tr]
      change f (F.map (a.a z)) = f (t.symm (F.map (φ.act 1 (a.a z))))
      rw [← onF,t.symm_apply_apply]
    · intro m hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
      exact Set.disjoint_left.mp (apart v hv) (mem_range_self x)
        ⟨y,Handles.Position.actInjective φ 1 hy⟩
    · intro m hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact loc v hv

section Lift
variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
  {p : E → B} {V A A' : Set B}

/-- A homotopy of the intermediate inclusion inside its unchanged range
gives an equivariant map of lifted pairs at time one. The map need only
respect the smaller subspace at the endpoint. -/
theorem endpoint (hp : regularCover p) (j : X → B) (hj : IsEmbedding j)
    (move : C(unitInterval × X,X)) (start : ∀ x, move (0,x) = x)
    (hV : V = range j) (ends : ∀ x, j x ∈ A → j (move (1,x)) ∈ A') :
    ∃ u : liftedPair p V A ⟶ liftedPair p V A',
      (∀ g, (pairAction p V A g).asHom ≫ u = u ≫ (pairAction p V A' g).asHom) ∧
      (∀ (y : fullLift p V) x, p y.val = j x → p (u.map y).val = j (move (1,x))) ∧
      ∀ (k : ℕ) (v : diskPair (k+1) ⟶ liftedPair p (range id) V),
        pushH k (sphereMap A v ≫ u) = pushH k (sphereMap A' v) := by
  subst V
  let a : fullLift p (range j) → X := fun y =>
    hj.toHomeomorph.symm ⟨p y.val,y.property⟩
  have ca : Continuous a := hj.toHomeomorph.symm.continuous.comp
    (((P202.Topology.coveringContinuous E B p hp.1).comp continuous_subtype_val).subtype_mk _)
  have ja (y) : j (a y) = p y.val := congrArg Subtype.val
    (hj.toHomeomorph.apply_symm_apply ⟨p y.val,y.property⟩)
  let F : C(fullLift p (range j) × unitInterval,B) :=
    ⟨fun z => j (move (z.2,a z.1)),
      hj.continuous.comp (move.continuous.comp (continuous_snd.prodMk (ca.comp continuous_fst)))⟩
  obtain ⟨L,⟨pr,zero⟩,_⟩ := HCover.homotopyLifting E B _ p hp.1 F
    ⟨Subtype.val,continuous_subtype_val⟩ (by
      intro y
      change p y.val = j (move (0,a y))
      rw [start,ja])
  have eq (y t) : p (L (y,t)) = j (move (t,a y)) := pr _
  let K : C(fullLift p (range j) × unitInterval,fullLift p (range j)) :=
    ⟨fun z => ⟨L z,_,(pr z).symm⟩,L.continuous.subtype_mk _⟩
  let u : liftedPair p (range j) A ⟶ liftedPair p (range j) A' :=
    ⟨TopCat.ofHom ⟨fun y => K (y,1),K.continuous.comp (continuous_id.prodMk continuous_const)⟩,by
      intro y hy
      change p (L (y,1)) ∈ A'
      rw [eq]
      exact ends _ ((ja y).symm ▸ (show p y.val ∈ A from hy))⟩
  refine ⟨u,?_,?_,?_⟩
  · intro g
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro y
    let z : fullLift p (range j) := ⟨g.val y.val,by change p (g.val y.val) ∈ range j; rw [g.property]; exact y.property⟩
    have az : a z = a y := hj.injective ((ja z).trans ((g.property _).trans (ja y).symm))
    have unique := (P202.Topology.covering_to_library hp.1).eq_of_comp_eq
      (L.continuous.comp (continuous_const (y := z) |>.prodMk continuous_id))
      (g.val.continuous.comp (L.continuous.comp (continuous_const (y := y) |>.prodMk continuous_id)))
      (by funext t; change p (L (z,t)) = p (g.val (L (y,t))); rw [g.property,eq,eq,az])
      0 (by change L (z,0) = g.val (L (y,0)); rw [zero,zero]; rfl)
    exact Subtype.ext (congrFun unique 1)
  · intro y x hx
    exact (eq y 1).trans (by rw [hj.injective ((ja y).trans hx)])
  · intro k v
    let s := sphereMap A v
    have H : P202Specs.PrismHomotopy.PairHomotopy (sphereMap A' v) (s ≫ u) :=
      ⟨⟨⟨fun z => K (s.map z.2,z.1),K.continuous.comp
        ((s.map.hom.continuous.comp continuous_snd).prodMk continuous_fst)⟩,
        fun x => Subtype.ext (zero (s.map x)),fun _ => rfl⟩,
        fun _ x => False.elim (x.property (mem_univ _))⟩
    exact (JointTopology.Singular.relativeHomology_conditional ℤ ℤ H _).1.symm

omit [TopologicalSpace B] in
theorem carryRows {V' : Set B} (eV : V = V') (sub : A ⊆ V) (sub' : A' ⊆ V')
    (h : DegreewiseShortExact (liftedSequence p (range id) sub))
    (h' : DegreewiseShortExact (liftedSequence p (range id) sub'))
    (u : liftedPair p V A ⟶ liftedPair p V A')
    (comm : ∀ g, (pairAction p V A g).asHom ≫ u = u ≫ (pairAction p V A' g).asHom)
    (hs : ∀ (k : ℕ) (v : diskPair (k+1) ⟶ liftedPair p (range id) V),
        pushH k (sphereMap A v ≫ u) = pushH k (sphereMap A' v))
    (v : Fin n → (diskPair (k+1) ⟶ liftedPair p (range id) V))
    (c : Fin n → (diskPair k ⟶ liftedPair p V A))
    (z : Fin n → H (diskPair k) k) (w : Fin n → DiskGen k)
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p)))
    (row : ∀ i, (connecting h (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p A V))
        (pushH (↑(k+1 : ℕ)) (v i) (w i)) =
      ∑ j, (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom
        (R i j) (pushH k (c j) (z j))) :
    ∃ (c' : Fin n → (diskPair k ⟶ liftedPair p V' A'))
      (v' : Fin n → (diskPair (k+1) ⟶ liftedPair p (range id) V')),
      (∀ j x, ((c' j).map x).val = (u.map ((c j).map x)).val) ∧
      (∀ i x, ((v' i).map x).val = ((v i).map x).val) ∧
      ∀ i, (connecting h' (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p A' V'))
        (pushH (↑(k+1 : ℕ)) (v' i) (w i)) =
      ∑ j, (rep (action p (MonoidHom.id _) V' A') k).asAlgebraHom
        (R i j) (pushH k (c' j) (z j)) := by
  subst V'
  refine ⟨fun j => c j ≫ u,v,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro i
  obtain ⟨e,eq⟩ := connectingDisk sub h (v i) (w i)
  obtain ⟨e',eq'⟩ := connectingDisk sub' h' (v i) (w i)
  have r := congrArg (pushH k u) (row i)
  rw [eq,pushTwice,hs,map_sum] at r
  rw [eq',r]
  apply Finset.sum_congr rfl
  intro j _
  have e := CoverMap.transportAction u (MonoidHom.id _) (MonoidHom.id _) comm k
    (R i j) (pushH k (c j) (z j))
  rw [MonoidAlgebra.mapDomainRingHom_id,pushTwice] at e
  exact e
end Lift

theorem ordered (φ : LevelPath L)
    {ms ms' : List (Mark L Y k q)} (eq : ms' = ms.map (shift φ))
    (hi : Fin n ≃ {m // m ∈ ms}) :
    ∃ hi' : Fin n ≃ {m // m ∈ ms'}, ∀ i, (hi' i).val = shift φ (hi i).val := by
  subst ms'
  let a : {m // m ∈ ms} → {m // m ∈ ms.map (shift φ)} :=
    fun x => ⟨shift φ x.val,List.mem_map_of_mem x.property⟩
  have bij : Function.Bijective a := by
    refine ⟨fun _ _ h => Subtype.ext (shiftInj φ (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx,e⟩ := List.mem_map.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  exact ⟨hi.trans (Equiv.ofBijective a bij),fun _ => rfl⟩

theorem reorder {lo lo' : Fin n ≃ {m // m ∈ T.lower.marks}}
    {hi hi' : Fin n ≃ {m // m ∈ blocks T.upper}} (h : Regular T lo hi) :
    Regular T lo' hi' := by
  obtain ⟨R,r,t⟩ := h
  refine ⟨fun j => R (lo.symm (lo' j)),?_,?_⟩
  · intro j
    simpa only [lo.apply_symm_apply] using r (lo.symm (lo' j))
  · intro i j
    simpa only [lo.apply_symm_apply,hi.apply_symm_apply] using
      t (hi.symm (hi' i)) (lo.symm (lo' j))

set_option maxHeartbeats 4200000 in
theorem prepare [ConnectedSpace E] (hp : regularCover p)
    (T : TwoLayer C k) (O : Nonempty (DetData.SmoothOrientation T.middle.smooth))
    (A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (inc : incidenceAt T p A) :
    ∃ S : TwoLayer C k, Nonempty (DetData.SmoothOrientation S.middle.smooth) ∧
      incidenceAt S p A ∧ ∀ (lo : Fin n ≃ {m // m ∈ S.lower.marks})
        (hi : Fin n ≃ {m // m ∈ blocks S.upper}), Regular S lo hi := by
  obtain ⟨lo,hi,h,c,v,z,w,gen,pc,pv,rows⟩ := inc
  obtain ⟨φ,R,read,reg⟩ := position T.lower lo (fun i => (hi i).val.1)
  obtain ⟨t,ht,onF,onB,H,h0,h1⟩ := extend T.intermediate φ
  let P : HandleLayer T.intermediate.outgoing C.outgoing (k+1) (d-k) :=
    { T.upper with
      beforeStrip := T.upper.beforeStrip ∘ t.symm
      marks := T.upper.marks.map (shift φ)
      handles := (shiftBatch φ t ht onF T.upper.handles).some }
  have base : P.old ∘ T.intermediate.incoming.map = C.incoming.map := by
    funext x
    change T.upper.old (t.symm (T.intermediate.incoming.map x)) = _
    rw [onB]
    exact congrFun T.upperBase x
  obtain ⟨K,germ⟩ := PairedUpperGlue.collars T.cylinder T.lower P T.lowerBase base
  let S : TwoLayer C k := ⟨K,T.initialLevel,T.middle,T.initial,T.cylinder,T.intermediate,
    T.lower,P,T.lowerBase,base,germ⟩
  have blockEq : blocks S.upper = (blocks T.upper).map (shift φ) := by
    change (T.upper.marks.map (shift φ)).map (fun m => (m.1,T.upper.afterStrip ∘ m.2)) = _
    unfold blocks
    rw [List.map_map,List.map_map]
    rfl
  obtain ⟨hi',eq⟩ := ordered φ blockEq hi
  have regular : Regular S lo hi' := by
    refine ⟨R,read,?_⟩
    intro i j
    rw [eq]
    exact reg i j
  refine ⟨S,O,?_,fun _ _ => reorder regular⟩
  have emb := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
  have rangeEq : range T.upper.old = range S.upper.old := by
    change _ = range (T.upper.old ∘ t.symm)
    rw [range_comp,t.symm.surjective.range_eq,image_univ]
  have ends (x) (hx : T.upper.old x ∈ MatrixDualSpec.bottom T) :
      T.upper.old (H (1,x)) ∈ MatrixDualSpec.bottom S := by
    obtain ⟨y,hy,e⟩ := hx
    have ex : T.lower.afterStrip y = x := emb.injective e
    rw [h1,← ex]
    exact ⟨y,hy,rfl⟩
  obtain ⟨u,comm,move,hs⟩ := endpoint hp T.upper.old emb H h0 rfl ends
  obtain ⟨_,_,h',_⟩ := Handles.stages S hp
  have sub (D : TwoLayer C k) : MatrixDualSpec.bottom D ⊆ range D.upper.old := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨c',v',ec,ev,rows'⟩ := carryRows rangeEq (sub T) (sub S) h h' u comm hs v c z w A rows
  refine ⟨lo,hi',h',c',v',z,w,gen,?_,?_,rows'⟩
  · intro i x
    rw [ec]
    have e := move ((c i).map x)
      (T.lower.afterStrip ((lo i).val.2 (axis k (d+1-k) (OneLayer.coord k x)))) (pc i x)
    rw [h1] at e
    exact e
  · intro i x
    rw [ev,eq]
    exact pv i x
end Position

/-- The remaining geometric construction has no covering or incidence inputs. -/
def GeometricDuality : Prop :=
  ∀ {d k l n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C k), 0 < n → 5 ≤ d → 2 ≤ k → 2 ≤ l → ∀ (sum : k+l=d), (k=2 ∨ l=2) →
    ∀ (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper}),
      ∃ U : TwoLayer (DualData.turn C) l, Nonempty (Opposite T U sum lo hi)

theorem onModel (h : SlideReversalSpec.statement)
    {d k l n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C k) (hd : 5 ≤ d) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (sum : k+l=d) (side : k=2 ∨ l=2)
    (o : Nonempty (GEO12.Orientation (space T.middle.toBody (by omega))))
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    {p : E → C.W.X} (hp : regularCover p)
    (A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (inc : incidenceAt T p A) :
    ∃ U : TwoLayer (DualData.turn C) l, incidenceAt U p (dual 1 A) :=
  h T hd hk hl sum side ((middleOrientable T (by omega)).mp o) hp A inc

namespace GeometryStep
open private retop from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedUpperGlue
open LowerBatchPair DualData PairedUpperGlue.Prefix JointTopology.ReorderData.Lower
open Topology

variable {A M₀ : HandleData.Closed.{0} d} {I : Cobordism A L}
  {V₀ : Cobordism L N} {Z : Cobordism A N}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y N} {q : ℕ}

/-- One cut in a layer, with the opposite batch presented from the far
end. The foot in the reverse batch is the original free face at the cut. -/
structure Split (I : Cobordism A L) (Z : Cobordism A N)
    (P : HandleLayer I.outgoing Z.outgoing k q) (lo : Fin n ≃ {m // m ∈ P.marks}) where
  trace : Cobordism L N
  join : Join I trace Z
  feet : Fin n → Framing N q k
  rev : Presented (turn trace) feet (fun i => (lo i).val.1)
  freeEq : ∀ i z, P.outgoing.map ((feet i).a z) = (lo i).val.2 (free z)
  track : C(L.X × unitInterval,Z.W.X)
  start : ∀ x, track (x,0) = P.old (I.outgoing.map x)
  finish : ∀ x, track (x,1) = join.i (I.outgoing.map x)

def SplitLayers : Prop :=
  ∀ {d k q n : ℕ} {A L N : HandleData.Closed.{0} d}
    {I : Cobordism A L} {Z : Cobordism A N}, 0 < n → 5 ≤ d → 2 ≤ k → 2 ≤ q →
    ∀ (P : HandleLayer I.outgoing Z.outgoing k q), P.old ∘ I.incoming.map = Z.incoming.map →
      ∀ lo : Fin n ≃ {m // m ∈ P.marks}, Nonempty (Split I Z P lo)

theorem remarkBatch {f ms} (P : Batch F k q G f ms) {J : Face Y M₀}
    (ran : range J.map = range G.map) : Nonempty (Batch F k q J f ms) := by
  cases P with
  | start G f hf h => exact ⟨.start J f hf (ran.trans h)⟩
  | @add X B H f ms p Y N G a b S tr apart loc =>
    obtain ⟨e,he,sur,eq⟩ := startPatch (F := G) (G := J) (identityDiffeo Y) ran
    let h := (Equiv.ofBijective e ⟨he.1.injective,sur⟩).toHomeomorphOfContinuousOpen
      he.1.continuous he.1.isOpenMap
    let R := S.endMap
    let R' : Replacement b M₀ := {
      keep := e ∘ R.keep
      insert := e ∘ R.insert
      kept := he.1.isEmbedding.comp R.kept
      inserted := he.1.isEmbedding.comp R.inserted
      keepSmooth := fun z m s r x hx => (R.keepSmooth z m s r x hx).trans (he.2 _ m s (R.keep ∘ r) x rfl)
      insertSmooth := fun z m s r x hx => (R.insertSmooth z m s r x hx).trans (he.2 _ m s (R.insert ∘ r) x rfl)
      meet := fun x y => (he.1.injective.eq_iff).trans (R.meet x y)
      quotientMap := by
        rw [show Sum.elim (e ∘ R.keep) (e ∘ R.insert) = h ∘ Sum.elim R.keep R.insert by
          funext x; cases x <;> rfl]
        exact h.isQuotientMap.comp R.quotientMap
      width := R.width
      pos := R.pos
      seam := e ∘ R.seam
      product := ⟨he.1.comp R.product.1,fun z m s r x hx =>
        (R.product.2 z m s r x hx).trans (he.2 _ m s (R.seam ∘ r) x rfl)⟩
      center := fun z hz => congrArg e (R.center z hz)
      sides := by
        intro z
        simpa only [Function.comp_apply,mem_range,he.1.injective.eq_iff] using R.sides z }
    have E (x) : J.map (e x) = G.map x := congrFun eq x
    let S' : Step H J b := ⟨S.glue,R',fun x => (E _).trans (S.oldEnd x),
      fun x => (E _).trans (S.newEnd x)⟩
    exact ⟨.add p a b S' tr apart loc⟩

theorem reverseCylinderWithEnds (c : Cylinder I) :
    ∃ u : Cylinder (turn I), ∀ x y, I.outgoing.map y = c.j (x,1) →
      I.incoming.map x = u.j (y,1) := by
  obtain ⟨e,he,sur,eq⟩ := cylinderTop c
  let h := (Equiv.ofBijective e ⟨he.1.injective,sur⟩).toHomeomorphOfContinuousOpen
    he.1.continuous he.1.isOpenMap
  let v := h.symm.prodCongr unitInterval.symmHomeomorph
  have j (x t) : (c.j ∘ v) (x,t) = c.j (h.symm x,unitInterval.symm t) := rfl
  refine ⟨⟨c.j ∘ v,⟨⟨c.product.1.1.comp v.isOpenEmbedding,?_⟩,c.product.2.comp v.surjective⟩,?_,?_⟩,?_⟩
  · intro _ m s f x _
    refine Iff.trans ?_ (c.product.1.2 _ m s (v ∘ f) x rfl)
    apply and_congr
    · have hc := he.2 _ m s (h.symm ∘ Prod.fst ∘ f) x rfl
      rw [show e ∘ h.symm ∘ Prod.fst ∘ f = Prod.fst ∘ f from funext fun y => h.apply_symm_apply _] at hc
      exact hc.symm
    · have rev (g : s → unitInterval) (a : ambient Subtype.val s g x) :
          ambient Subtype.val s (unitInterval.symm ∘ g) x := by
        obtain ⟨D,o,hx,r,hr,ar⟩ := a
        exact ⟨D,o,hx,fun z => 1-r z,contDiffOn_const.sub hr,
          ar.mono fun z hz => congrArg (fun t : ℝ => 1-t) hz⟩
      refine ⟨rev _,fun a => ?_⟩
      simpa only [Function.comp_def,unitInterval.symm_symm] using rev (unitInterval.symm ∘ Prod.snd ∘ f) a
  · intro x
    rw [j,unitInterval.symm_zero,← eq]
    exact congrArg I.outgoing.map (h.apply_symm_apply _)
  · have E : (fun x => (c.j ∘ v) (x,1)) = I.incoming.map ∘ h.symm := by
      funext x
      rw [j,unitInterval.symm_one,c.base]
      rfl
    rw [E,range_comp,h.symm.surjective.range_eq,image_univ]
    rfl

  · intro x y hy
    have e' : y = h x := faceInj _ (hy.trans (eq x).symm)
    change I.incoming.map x = c.j (h.symm y,unitInterval.symm 1)
    rw [e',unitInterval.symm_one,h.symm_apply_apply,c.base]

theorem reverseCylinder (c : Cylinder I) : Nonempty (Cylinder (turn I)) :=
  (reverseCylinderWithEnds c).nonempty

theorem mapOrder {X Y : Type} (s : List X) {f : X → Y} (inj : Function.Injective f) :
    ∃ e : {m // m ∈ s} ≃ {m // m ∈ s.map f}, ∀ x, (e x).val = f x.val := by
  let a : {m // m ∈ s} → {m // m ∈ s.map f} := fun x => ⟨f x.val,List.mem_map_of_mem x.property⟩
  have bij : Function.Bijective a := by
    refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx,e⟩ := List.mem_map.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  exact ⟨Equiv.ofBijective a bij,fun _ => rfl⟩

theorem postOrder {D : Body.{0} (d+1)} (s : List (Mark L Y k q))
    {f : Y.X → D.X} (inj : Function.Injective f) :
    ∃ e : {m // m ∈ s} ≃ {m // m ∈ s.map (fun m => (m.1,f ∘ m.2))},
      ∀ x, (e x).val.1 = x.val.1 := by
  let g : Mark L Y k q → Mark L D k q := fun m => (m.1,f ∘ m.2)
  have ig : Function.Injective g := by
    intro x y h
    exact Prod.ext (show (g x).1 = (g y).1 from congrArg Prod.fst h)
      (funext fun z => inj (congrFun (congrArg Prod.snd h) z))
  obtain ⟨e,he⟩ := mapOrder s ig
  exact ⟨e,fun x => congrArg Prod.fst (he x)⟩

theorem absorbCylinder (c : Cylinder I) (J : Join I V₀ Z) :
    ∃ f, IsDiffeomorphism V₀.W.smooth Z.W.smooth f ∧
      range (f ∘ V₀.incoming.map) = range Z.incoming.map ∧
      f ∘ V₀.outgoing.map = Z.outgoing.map := by
  obtain ⟨u⟩ := reverseCylinder c
  obtain ⟨K,v,top⟩ := initial L
  obtain ⟨f,hf,eq⟩ := productIdentification (W := K.W) (Y := I.W)
    v.product.1 v.product.2 u.product.1 u.product.2
  have base : f ∘ K.incoming.map = (turn I).incoming.map := by
    funext x
    rw [Function.comp_apply,← v.base,eq,u.base]
  have ran : range (turn I).outgoing.map = range (f ∘ K.outgoing.map) := by
    rw [← u.top]
    exact congrArg range (funext fun x => by rw [Function.comp_apply,← top,eq])
  obtain ⟨g,hg,hout,hin⟩ := absorbStart v top J.reverse hf ran base
  refine ⟨g,hg,?_,hin⟩
  change range (g ∘ (turn V₀).outgoing.map) = range (turn Z).outgoing.map
  rw [hout,J.reverse.top,range_comp,← ran,range_comp J.reverse.j]

theorem lowerBuilt {P : HandleLayer I.outgoing Z.outgoing k q}
    {lo : Fin n ≃ {m // m ∈ P.marks}} (c : Cylinder I) (S : Split I Z P lo) :
    Nonempty (Built S.rev.I (turn Z) S.feet (fun _ _ => False)) := by
  obtain ⟨f,hf,rf,ofe⟩ := absorbCylinder c S.join
  obtain ⟨J,eq,sep,cov⟩ := retop (turn Z) _ ((diffeoProduct (Y := S.trace.W)
    (Z := Z.W) hf).1.1.isEmbedding.comp (faceEmbedding S.trace.incoming)) (by
      intro z m s r x hx
      exact (facePlots S.trace.incoming z m s r x hx).trans
        ((diffeoProduct (Y := S.trace.W) (Z := Z.W) hf).1.2 _ m s _ x (congrArg S.trace.incoming.map hx))) rf
  obtain ⟨_,_,p,rfl,rfl,_⟩ := retargetBatch (J := J) S.rev.batch hf eq.symm
  obtain ⟨p'⟩ := remarkBatch (J := Z.incoming) p (by rw [eq]; exact rf.symm)
  obtain ⟨e,he⟩ := postOrder (D := Z.W) S.rev.ms
    (diffeoProduct (Y := S.trace.W) (Z := Z.W) hf).1.1.injective
  refine ⟨⟨_,_,p',?_,S.rev.labels.trans e,fun i => (he _).trans (S.rev.foot i),fun _ _ h => h.elim⟩⟩
  rw [Function.comp_assoc,S.rev.base]
  exact ofe

theorem ofSplit (split : SplitLayers) : GeometricDuality := by
  intro d k l n L N C T hn hd hk hl sum side lo hi
  have eq : l = d-k := by omega
  subst l
  obtain ⟨e,he⟩ := postOrder (D := C.W) T.upper.marks
    (PairedLowerLinks.injectiveExtension T.upper.extension)
  let order := hi.trans e.symm
  have ord (i) : (order i).val.1 = (hi i).val.1 := by
    have h := he (order i)
    rw [show e (order i) = hi i from e.apply_symm_apply _] at h
    exact h.symm
  obtain ⟨X⟩ := split (I := T.initial) (Z := T.intermediate) hn hd hk (by omega)
    T.lower T.lowerBase lo
  obtain ⟨Y⟩ := split (I := T.intermediate) (Z := C) hn hd (by omega) (by omega)
    T.upper T.upperBase order
  obtain ⟨B⟩ := lowerBuilt T.cylinder X
  obtain ⟨V,iv,bv,feet,level⟩ := relativeOfSlide slide hd (by omega) hk (by omega)
    X.rev.c X.rev.top B Y.join.reverse
  obtain ⟨D,id,old,foot⟩ := reindexUpper (show d-k+1=d+1-k by omega) (show d-(d-k)=k by omega) V iv
  have baseD : D.old ∘ (turn Y.trace).incoming.map = (turn C).incoming.map := by
    rw [old]; exact bv
  obtain ⟨R,ir,oldR,freeR⟩ := cutLayer (show d+1-(d-k)=k+1 by omega)
    Y.rev.batch (by omega) Y.rev.labels (fun i => (order i).val.1) Y.rev.freeEq
  have low : R.old ∘ Y.rev.I.incoming.map = (turn Y.trace).incoming.map := by
    rw [oldR]; exact Y.rev.base
  have high : D.old ∘ (turn Y.trace).incoming.map = (turn C).incoming.map := baseD
  obtain ⟨K,germ⟩ := PairedUpperGlue.collars (C := turn C) (J := turn Y.trace)
    Y.rev.c R D low high
  let U : TwoLayer (turn C) (d-k) := ⟨K,N,T.middle,Y.rev.I,Y.rev.c,turn Y.trace,R,D,low,high,germ⟩
  refine ⟨U,⟨⟨Homeomorph.refl _,fun _ _ _ _ _ _ => Iff.rfl,ir,id,?_,?_,
    Y.track,Y.start,?_⟩⟩⟩
  · intro i z
    rw [← ord]
    exact freeR i z
  · intro j z
    rw [foot,feet]
    exact X.freeEq j _
  · intro x
    refine (Y.finish x).trans ?_
    change Y.join.i (T.intermediate.outgoing.map x) = D.old (Y.trace.incoming.map x)
    rw [old]
    exact ((Y.join.meet _ _).mpr ⟨x,rfl,rfl⟩).trans (level x).symm

end GeometryStep

namespace Empty
open JointTopology.ReorderData.Lower DualData

theorem emptyBatch {q : ℕ} {W Y : Body.{0} (d+1)}
    {F : Face W L} {G : Face Y N} {f ms} (B : Batch F k q G f ms) (h : ms = []) :
    IsDiffeomorphism W.smooth Y.smooth f ∧ range G.map = range (f ∘ F.map) := by
  cases B with
  | start _ _ hf hr => exact ⟨hf,hr⟩
  | add => simp at h

theorem through {A M : HandleData.Closed.{0} d} {I : Cobordism A L}
    {Z : Cobordism A N} {D : Cobordism A M} {q : ℕ}
    (c : Cylinder D) (j : D.W.X → I.W.X) (dj : IsDiffeomorphism D.W.smooth I.W.smooth j)
    (base : j ∘ D.incoming.map = I.incoming.map)
    (top : range I.outgoing.map = range (j ∘ D.outgoing.map))
    (P : HandleLayer I.outgoing Z.outgoing k q) (bot : P.old ∘ I.incoming.map = Z.incoming.map)
    (emp : P.marks = []) : Nonempty (Cylinder Z) := by
  obtain ⟨hf,hr⟩ := emptyBatch P.handles emp
  let := I.compact
  let := batchCompact P.handles
  obtain ⟨g,hg,out,fix⟩ := JointTopology.Surgery.Strip.absorb
    JointTopology.Surgery.Strip.signedExistence P.extension
  let u := g ∘ P.beforeStrip ∘ j
  have du : IsDiffeomorphism D.W.smooth Z.W.smooth u := composeDiffeo
    (W := D.W) (Y := P.cut) (Z := Z.W) (composeDiffeo (Y := I.W) dj hf) hg
  obtain ⟨h,sur⟩ := diffeoProduct (Y := D.W) (Z := Z.W) du
  refine ⟨⟨u ∘ c.j,⟨⟨h.1.comp c.product.1.1,fun _ m s f x _ =>
    (c.product.1.2 _ m s f x rfl).trans (h.2 _ m s (c.j ∘ f) x rfl)⟩,sur.comp c.product.2⟩,?_,?_⟩⟩
  · intro x
    rw [Function.comp_apply,c.base]
    change g (P.beforeStrip ((j ∘ D.incoming.map) x)) = _
    rw [base]
    have e : P.afterStrip (P.beforeStrip (I.incoming.map x)) = Z.incoming.map x := congrFun bot x
    exact (fix _ (e.symm ▸ (Z.incoming.incl x).property)).trans e
  · change range (u ∘ (fun x => c.j (x,1))) = _
    rw [range_comp,c.top,← out,range_comp g,hr,range_comp P.beforeStrip,top,range_comp j]
    simp only [u,image_image,Function.comp_def]

theorem extendCylinder {A : HandleData.Closed.{0} d} {I : Cobordism A L}
    {Z : Cobordism A N} {q : ℕ} (c : Cylinder I)
    (P : HandleLayer I.outgoing Z.outgoing k q) (bot : P.old ∘ I.incoming.map = Z.incoming.map)
    (emp : P.marks = []) : Nonempty (Cylinder Z) :=
  through (I := I) c id (identityDiffeo I.W) rfl rfl P bot emp

def idle {W : Body.{0} (d+1)} {q : ℕ} (G : Face W L) (h : k+q=d+1) : HandleLayer G G k q :=
  ⟨h,W,G,id,[],.start G id (identityDiffeo _) rfl,id,.skip⟩

theorem zero [ConnectedSpace E] (hp : regularCover p) (T : TwoLayer C k)
    (hl : l ≤ d)
    (A : Matrix (Fin 0) (Fin 0) (RingOf (deckGroup p))) (inc : incidenceAt T p A) :
    ∃ U : TwoLayer (turn C) l, incidenceAt U p (dual 1 A) := by
  obtain ⟨lo,hi,_⟩ := inc
  have low : T.lower.marks = [] := by
    by_contra h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
    exact (fun i => i.elim0) (lo.symm ⟨x,hx⟩)
  have high : T.upper.marks = [] := by
    by_contra h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
    exact (fun i => i.elim0) (hi.symm ⟨_,List.mem_map_of_mem hx⟩)
  obtain ⟨c⟩ := extendCylinder (Z := T.intermediate) T.cylinder T.lower T.lowerBase low
  obtain ⟨b⟩ := extendCylinder (Z := C) c T.upper T.upperBase high
  obtain ⟨a⟩ := GeometryStep.reverseCylinder b
  let P := idle (turn C).outgoing (show l+(d+1-l)=d+1 by omega)
  let Q := idle (turn C).outgoing (show l+1+(d-l)=d+1 by omega)
  obtain ⟨K,germ⟩ := PairedUpperGlue.collars (C := turn C) (J := turn C) a P Q rfl rfl
  let U : TwoLayer (turn C) l := ⟨K,L,L,turn C,a,turn C,P,Q,rfl,rfl,germ⟩
  obtain ⟨_,_,e,_⟩ := Handles.stages (C := turn C) U hp
  let : IsEmpty {m // m ∈ U.lower.marks} := ⟨fun x => List.not_mem_nil x.property⟩
  let : IsEmpty {m // m ∈ blocks U.upper} := ⟨fun x => List.not_mem_nil x.property⟩
  exact ⟨U,Equiv.equivOfIsEmpty _ _,Equiv.equivOfIsEmpty _ _,e,(fun i => i.elim0),(fun i => i.elim0),
    (fun i => i.elim0),(fun i => i.elim0),(fun i => i.elim0),(fun i => i.elim0),(fun i => i.elim0),(fun i => i.elim0)⟩

end Empty
theorem ofGeometry (geom : GeometricDuality) : SlideReversalSpec.statement := by
  intro d k l n L N C T hd hk hl sum side o E _ _ p hp A inc
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact Empty.zero hp T (by omega) A inc
  obtain ⟨S,orient,h,reg⟩ := Position.prepare hp T o A inc
  have pos : 0 < d := by omega
  obtain ⟨F,el,rows,proj⟩ := sideOfIncidence (M := space S.middle.toBody pos)
    hp S (Homeomorph.refl _) A h
  obtain ⟨U,⟨Z⟩⟩ := geom S hn hd hk hl sum side F.lo F.hi
  obtain ⟨R,read,tr⟩ := reg F.lo F.hi
  exact ⟨U,reverseOfWalls hp pos (by omega) (by omega) sum orient F el
    ⟨Z,R,read,tr⟩ proj A rows⟩


namespace GeometryStep
open JointTopology.Surgery.Strip JointTopology.ReorderData.Lower Topology
variable {A : HandleData.Closed.{0} d} {I : Cobordism A L} {Z : Cobordism A N}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y L} {q : ℕ}

theorem pushTrack {s : Layer W Y L} (b : Signed s) (a : Stretch b.r) :
    ∃ H : C(unitInterval × Y.X,Y.X), (∀ x, H (0,x) = x) ∧ ∀ x, H (1,x) = b.push a x := by
  let := Y.smooth.topologicalManifold.hausdorff
  let := L.closed.1
  let r : Icc (-b.r/2) (1:ℝ) → Ioc (-b.r) (1:ℝ) :=
    fun u => ⟨u.val,lt_of_lt_of_le (by linarith [b.pos]) u.property.1,u.property.2⟩
  have cr : Continuous r := continuous_subtype_val.subtype_mk _
  have cp := (isCompact_univ : IsCompact (univ : Set L.X)).prod (isCompact_range cr)
  have cm : Continuous (b.move a) := continuous_fst.prodMk
    (((a.smooth.continuous.comp (continuous_subtype_val.comp continuous_snd)).min
      continuous_const).subtype_mk _)
  let f : C(unitInterval × Band L b.r,Band L b.r) :=
    ⟨fun p => (p.2.1,⟨(1-p.1.val)*p.2.2.val+p.1.val*(b.move a p.2).2.val,
      convex_Ioc (𝕜 := ℝ) _ _ p.2.2.property (b.move a p.2).2.property
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩),by have cf := a.smooth.continuous; fun_prop⟩
  have val (t x) : (f (t,x)).2.val = (1-t.val)*x.2.val+t.val*(b.move a x).2.val := rfl
  obtain ⟨H,inH,outH⟩ := Position.patch b.j b.prod.1 f cp (by
    intro t x h
    have lt : x.2.val < -b.r/2 := lt_of_not_ge fun le =>
      h ⟨trivial,⟨⟨_,le,x.2.property.2⟩,rfl⟩⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [val]
    have m : (b.move a x).2.val = x.2.val := by
      change min (a.f x.2.val) 1 = _
      rw [a.fixed _ lt.le,min_eq_left x.2.property.2]
    rw [m]
    ring)
  refine ⟨H,?_,?_⟩
  · intro x
    by_cases h : x ∈ range b.j
    · obtain ⟨z,rfl⟩ := h
      rw [inH]
      exact congrArg b.j (Prod.ext rfl (Subtype.ext (by rw [val]; simp)))
    exact outH _ _ h
  · intro x
    by_cases h : x ∈ range b.j
    · obtain ⟨z,rfl⟩ := h
      rw [inH,b.push_j]
      exact congrArg b.j (Prod.ext rfl (Subtype.ext (by rw [val]; simp)))
    exact (outH _ _ h).trans (b.outside a h).symm

theorem absorbTrack [CompactSpace W.X] {f} (ext : Extension F G f) :
    ∃ g, IsDiffeomorphism W.smooth Y.smooth g ∧ g ∘ F.map = G.map ∧
      (∀ x, f x ∈ boundary Y.smooth → g x = f x) ∧
      ∃ H : C(unitInterval × W.X,Y.X), (∀ x, H (0,x) = f x) ∧ ∀ x, H (1,x) = g x := by
  cases ext with
  | skip => exact ⟨id,identityDiffeo W,rfl,fun _ _ => rfl,⟨Prod.snd,continuous_snd⟩,
      fun _ => rfl,fun _ => rfl⟩
  | strip G s bot top =>
    obtain ⟨b⟩ := signedExistence s
    obtain ⟨a⟩ := stretch b.pos
    obtain ⟨H,h0,h1⟩ := pushTrack b a
    refine ⟨_,b.diffeo a,?_,fun x hx => b.push_fixed a hx (mem_range_self _),
      ⟨fun p => H (p.1,s.old p.2),H.continuous.comp (continuous_fst.prodMk
        ((continuous_iff_continuousAt.mpr fun x => (s.oldEmb.1 x).1).comp continuous_snd))⟩,
      fun _ => h0 _,fun _ => h1 _⟩
    funext x
    rw [Function.comp_apply,Function.comp_apply,← bot,← s.bottom,b.push_bottom,top]

theorem concat {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (u v : C(X × unitInterval,Y)) (h : ∀ x, u (x,1) = v (x,0)) :
    ∃ w : C(X × unitInterval,Y), (∀ x, w (x,0) = u (x,0)) ∧ ∀ x, w (x,1) = v (x,1) := by
  let e (r : C(X × unitInterval,Y)) (t : unitInterval) : C(X,Y) :=
    ⟨fun x => r (x,t),r.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let H : (e u 0).Homotopy (e u 1) :=
    ⟨⟨u ∘ Prod.swap,u.continuous.comp continuous_swap⟩,fun _ => rfl,fun _ => rfl⟩
  let K : (e u 1).Homotopy (e v 1) :=
    ⟨⟨v ∘ Prod.swap,v.continuous.comp continuous_swap⟩,fun x => (h x).symm,fun _ => rfl⟩
  exact ⟨⟨(H.trans K) ∘ Prod.swap,(H.trans K).continuous.comp continuous_swap⟩,
    (H.trans K).map_zero_left,(H.trans K).map_one_left⟩

def SplitBatch : Prop :=
  ∀ {d k q n : ℕ} {A L N : HandleData.Closed.{0} d}
    {I : Cobordism A L} {Z : Cobordism A N}, 0 < n → 5 ≤ d → 2 ≤ k → 2 ≤ q →
    ∀ {f ms} (P : Batch I.outgoing k q Z.outgoing f ms) (dim : k+q=d+1),
      f ∘ I.incoming.map = Z.incoming.map →
      ∀ lo : Fin n ≃ {m // m ∈ ms},
        Nonempty (Split I Z ⟨dim,Z.W,Z.outgoing,f,ms,P,id,.skip⟩ lo)

theorem ofBatch (split : SplitBatch) : SplitLayers := by
  intro d k q n A L N I Z hn hd hk hq P base lo
  let := I.compact
  let := batchCompact P.handles
  obtain ⟨g,hg,top,fix,H,h0,h1⟩ := absorbTrack P.extension
  obtain ⟨_,_,B,rfl,rfl,_⟩ := retargetBatch P.handles hg top
  have bot : (g ∘ P.beforeStrip) ∘ I.incoming.map = Z.incoming.map := by
    funext x
    have eq : P.afterStrip (P.beforeStrip (I.incoming.map x)) = Z.incoming.map x := congrFun base x
    exact (fix _ (eq.symm ▸ (Z.incoming.incl x).property)).trans eq
  have inj := (diffeoProduct (Y := P.cut) (Z := Z.W) hg).1.1.injective
  let push : Mark L P.cut k q → Mark L Z.W k q := fun m => (m.1,g ∘ m.2)
  have ip : Function.Injective push := by
    intro x y e
    exact Prod.ext (show (push x).1 = (push y).1 from congrArg Prod.fst e)
      (funext fun z => inj (congrFun (congrArg Prod.snd e) z))
  obtain ⟨e,he⟩ := mapOrder P.marks ip
  obtain ⟨S⟩ := split (I := I) (Z := Z) hn hd hk hq B P.dim bot (lo.trans e)
  have rev : Nonempty (LowerBatchPair.Presented (DualData.turn S.trace) S.feet
      (fun i => (lo i).val.1)) := by
    have eq : (fun i => (lo i).val.1) = (fun i => ((lo.trans e) i).val.1) :=
      funext fun i => (congrArg Prod.fst (he (lo i))).symm
    rw [eq]
    exact ⟨S.rev⟩
  let u : C(L.X × unitInterval,Z.W.X) := ⟨fun p => H (p.2,P.beforeStrip (I.outgoing.map p.1)),
    H.continuous.comp (continuous_snd.prodMk
      (((LayerRetract.batchMotion P.handles).1.1.continuous.comp (faceEmbedding I.outgoing).continuous).comp
        continuous_fst))⟩
  obtain ⟨w,w0,w1⟩ := concat u S.track (fun x => (h1 _).trans (S.start x).symm)
  refine ⟨⟨S.trace,S.join,S.feet,rev.some,?_,w,fun x => (w0 x).trans (h0 _),
    fun x => (w1 x).trans (S.finish x)⟩⟩
  intro i z
  apply inj
  have f : Z.outgoing.map ((S.feet i).a z) = (e (lo i)).val.2 (free z) := S.freeEq i z
  rw [he] at f
  exact (congrFun top _).trans f

end GeometryStep

theorem reduction (split : GeometryStep.SplitBatch) : SlideReversalSpec.statement :=
  ofGeometry (GeometryStep.ofSplit (GeometryStep.ofBatch split))


namespace GeometryStep
open LowerBatchPair DualData JointTopology.ReorderData.Lower QuadraticTransport
open private consLabels from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LowerBatchPair
open private retop from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedUpperGlue
variable {A M₀ : HandleData.Closed.{0} d} {I : Cobordism A L}
  {Z : Cobordism A N} {q : ℕ}

/-- Cutting the first summand away from one step. The seam on the left
only needs to be homotopic to its original inclusion. -/
def RestrictStep : Prop :=
  ∀ {d k q : ℕ} {A L M N : HandleData.Closed.{0} d}
    {I : Cobordism A L} {V : Cobordism L M} {X : Cobordism A M} {Z : Cobordism A N}
    {a : Framing M k q}, 5 ≤ d → 2 ≤ k → 2 ≤ q →
    ∀ (J : Join I V X) (S : Step X.outgoing Z.outgoing a),
      S.glue.old ∘ X.incoming.map = Z.incoming.map →
      ∃ (D : Cobordism L N) (K : Join I D Z) (T : Step V.outgoing D.outgoing a),
        T.endMap = S.endMap ∧ T.glue.old ∘ V.incoming.map = D.incoming.map ∧
        ∃ H : C(L.X × unitInterval,Z.W.X),
          (∀ x, H (x,0) = S.glue.old (J.i (I.outgoing.map x))) ∧
          ∀ x, H (x,1) = K.i (I.outgoing.map x)

/-- Duality on a cylinder with both sets of wall coordinates specified. -/
def DualBatch : Prop :=
  ∀ {d k q n : ℕ} {L N : HandleData.Closed.{0} d} {V : Cobordism L N}
    {a : Fin n → Framing L k q} {b : Fin n → Framing N q k},
    5 ≤ d → 2 ≤ k → 2 ≤ q → k+q=d+1 → Presented V a b → Nonempty (Presented (turn V) b a)

structure Front (I : Cobordism A L) (Z : Cobordism A N) (f : I.W.X → Z.W.X)
    (ms : List (Mark L Z.W k q)) where
  trace : Cobordism L N
  join : Join I trace Z
  size : ℕ
  lo : Fin size ≃ {m // m ∈ ms}
  feet : Fin size → Framing N q k
  pres : Presented trace (fun i => (lo i).val.1) feet
  freeEq : ∀ i z, Z.outgoing.map ((feet i).a z) = (lo i).val.2 (free z)
  keep : ∀ x y, (∀ m ∈ ms, x ∉ range m.1.a) →
    Z.outgoing.map y = f (I.outgoing.map x) →
    trace.outgoing.map y = pres.j (pres.I.outgoing.map x)
  track : C(L.X × unitInterval,Z.W.X)
  start : ∀ x, track (x,0) = f (I.outgoing.map x)
  finish : ∀ x, track (x,1) = join.i (I.outgoing.map x)

theorem transportJoin {B : Cobordism L M₀} {D : Cobordism A M₀}
    (J : Join I B D) {w : D.W.X → Z.W.X} (dw : IsDiffeomorphism D.W.smooth Z.W.smooth w)
    (left : w ∘ J.i ∘ I.incoming.map = Z.incoming.map)
    (G : Face B.W N) (sep : Disjoint (range B.incoming.incl) (range G.incl))
    (cov : range B.incoming.incl ∪ range G.incl = univ)
    (out : Z.outgoing.map = (w ∘ J.j) ∘ G.map) :
    ∃ Q : Join I ⟨B.W,B.compact,B.incoming,G,sep,cov⟩ Z, Q.i = w ∘ J.i ∧ Q.j = w ∘ J.j := by
  obtain ⟨pw,sw⟩ := diffeoProduct (Y := D.W) (Z := Z.W) dw
  let V : Cobordism L N := ⟨B.W,B.compact,B.incoming,G,sep,cov⟩
  have ip : ∀ x, matchesAt (charts I.W.smooth) (charts Z.W.smooth) (w ∘ J.i) x :=
    fun x n s p y hy => (J.ip x n s p y hy).trans (pw.2 _ n s _ y rfl)
  have jp : ∀ x, matchesAt (charts B.W.smooth) (charts Z.W.smooth) (w ∘ J.j) x :=
    fun x n s p y hy => (J.jp x n s p y hy).trans (pw.2 _ n s _ y rfl)
  have ei := pw.1.isEmbedding.comp J.reverse.emb
  have ej := pw.1.isEmbedding.comp J.emb
  let Q : Join I V Z := {
    i := w ∘ J.i
    j := w ∘ J.j
    left := DGlue.embeddingOfMatches ei (DGlue.smoothOfMatches ei.continuous ip) ip
    right := DGlue.embeddingOfMatches ej (DGlue.smoothOfMatches ej.continuous jp) jp
    ip := ip
    jp := jp
    bot := left.symm
    top := out
    meet := fun x y => pw.1.injective.eq_iff.trans (J.meet x y)
    sur := by
      intro z
      obtain ⟨p,rfl⟩ := sw z
      obtain ⟨x,rfl⟩ := J.sur p
      exact ⟨x,by cases x <;> rfl⟩
    l := J.l
    r := J.r
    seam := w ∘ J.seam
    prod := ⟨pw.1.comp J.prod.1,fun z n s p y hy =>
      (J.prod.2 z n s p y hy).trans (pw.2 _ n s _ y rfl)⟩
    neg := fun z hz => congrArg w (J.neg z hz)
    pos := fun z hz => congrArg w (J.pos z hz) }
  exact ⟨Q,rfl,rfl⟩

theorem cylinderJoin (I : Cobordism A L) :
    ∃ (K : Cobordism L L) (c : Cylinder K) (_ : Join I K I),
      ∀ x, c.j (x,1) = K.outgoing.map x := by
  obtain ⟨K,c,top⟩ := initial L
  obtain ⟨l,_,_⟩ := DCollar.disjoint I.outgoing I.incoming I.separate.symm
  obtain ⟨r,_,_⟩ := DCollar.disjoint K.incoming K.outgoing K.separate
  obtain ⟨D,J,_,_⟩ := joinAt I K l r
  obtain ⟨g,⟨sg,u,su,gu,ug⟩,eg,ig⟩ := J.absorb c top
  let w := u
  obtain ⟨pw,sw⟩ := diffeoProduct (Y := D.W) (Z := I.W) ⟨su,g,sg,ug,gu⟩
  have left : w ∘ J.i ∘ I.incoming.map = I.incoming.map := by
    rw [← J.bot,← ig]
    exact funext fun x => gu _
  have out : I.outgoing.map = (w ∘ J.j) ∘ K.outgoing.map := by
    exact (funext fun x => (gu (I.outgoing.map x)).symm).trans
      (congrArg (fun v => w ∘ v) (eg.trans J.top))
  obtain ⟨Q,_,_⟩ := transportJoin (Z := I) J (w := w) ⟨su,g,sg,ug,gu⟩ left
    K.outgoing K.separate K.cover out
  exact ⟨K,c,Q,top⟩

theorem isolate (restrict : RestrictStep) (hd : 5 ≤ d) (hk : 2 ≤ k) (hq : 2 ≤ q)
    {a : Framing L k q} (S : Step I.outgoing Z.outgoing a)
    (base : S.glue.old ∘ I.incoming.map = Z.incoming.map) :
    ∃ (V : Cobordism L N) (_ : Join I V Z) (K : Cobordism N N) (c : Cylinder K)
      (T : Step K.outgoing V.incoming (exchanged S.endMap)),
      (∀ x, c.j (x,1) = K.outgoing.map x) ∧ T.glue.old ∘ K.incoming.map = V.outgoing.map ∧
      Restores S.endMap T.endMap := by
  obtain ⟨B,c,J,h⟩ := cylinderJoin I
  obtain ⟨V,Q,R,e,b,_⟩ := restrict hd hk hq J S base
  obtain ⟨l,r,_⟩ := DCollar.disjoint V.incoming V.outgoing V.separate
  let U : Trace a V := ⟨⟨l,r⟩,B.W,c.j,c.product,B.outgoing,fun x => (h x).symm,R,
    fun x => by rw [c.base]; exact congrFun b x⟩
  obtain ⟨K,u,t⟩ := initial N
  refine ⟨V,Q,K,u,?_⟩
  rw [← e]
  obtain ⟨D,rest⟩ := JointTopology.Surgery.dualTrace U
  obtain ⟨T,bot,_,_,eq⟩ := onInitial u t D
  exact ⟨T,t,bot,eq.symm ▸ rest⟩

theorem startFront {f : I.W.X → Z.W.X} (hf : IsDiffeomorphism I.W.smooth Z.W.smooth f)
    (ran : range Z.outgoing.map = range (f ∘ I.outgoing.map))
    (bot : f ∘ I.incoming.map = Z.incoming.map) :
    Nonempty (Front I Z f ([] : List (Mark L Z.W k q))) := by
  obtain ⟨K,c,top⟩ := initial L
  obtain ⟨l,_,_⟩ := DCollar.disjoint I.outgoing I.incoming I.separate.symm
  obtain ⟨r,_,_⟩ := DCollar.disjoint K.incoming K.outgoing K.separate
  obtain ⟨D,J,_,_⟩ := joinAt I K l r
  obtain ⟨g,⟨sg,u,su,gu,ug⟩,eg,ig⟩ := J.absorb c top
  let w := f ∘ u
  have dw : IsDiffeomorphism D.W.smooth Z.W.smooth w :=
    composeDiffeo (Y := I.W) ⟨su,g,sg,ug,gu⟩ hf
  obtain ⟨pw,sw⟩ := diffeoProduct (Y := D.W) (Z := Z.W) dw
  have left : w ∘ J.i ∘ I.incoming.map = Z.incoming.map := by
    rw [← J.bot,← ig]
    exact (funext fun x => congrArg f (gu _)).trans bot
  have right : w ∘ J.j ∘ K.outgoing.map = f ∘ I.outgoing.map := by
    rw [← J.top,← eg]
    exact funext fun x => congrArg f (gu _)
  obtain ⟨e,he,se,ee⟩ := startPatch (F := I.outgoing) (G := Z.outgoing) hf ran
  let h := (Equiv.ofBijective e ⟨he.1.injective,se⟩).toHomeomorphOfContinuousOpen
    he.1.continuous he.1.isOpenMap
  let a := K.outgoing.map ∘ h.symm
  have ra : range a = range K.outgoing.map := by
    unfold a; rw [range_comp,h.symm.surjective.range_eq,image_univ]
  have sa : ∀ x, matchesAt (charts N.smooth) (charts K.W.smooth) a x := by
    intro x n s p y _
    have eq := he.2 _ n s (h.symm ∘ p) y rfl
    rw [show e ∘ h.symm ∘ p = p from funext fun z => h.apply_symm_apply _] at eq
    exact eq.symm.trans (facePlots K.outgoing _ n s _ y rfl)
  obtain ⟨G,hG,sep,cov⟩ := retop K a ((faceEmbedding K.outgoing).comp h.symm.isEmbedding) sa ra
  let V : Cobordism L N := ⟨K.W,K.compact,K.incoming,G,sep,cov⟩
  have out : Z.outgoing.map = (w ∘ J.j) ∘ G.map := by
    funext y
    obtain ⟨x,rfl⟩ := se y
    rw [hG]
    change Z.outgoing.map (h x) = w (J.j (K.outgoing.map (h.symm (h x))))
    rw [h.symm_apply_apply]
    exact congrFun (ee.trans right.symm) x
  obtain ⟨Q,qi,qj⟩ := transportJoin (Z := Z) J dw left G sep cov out
  have ej := pw.1.isEmbedding.comp J.emb
  let H : C(L.X × unitInterval,Z.W.X) :=
    ⟨fun p => w (J.j (c.j (p.1,unitInterval.symm p.2))),pw.1.continuous.comp
      (J.emb.continuous.comp (c.product.1.1.continuous.comp (by fun_prop)))⟩
  let empty (Y : Body.{0} (d+1)) : Fin 0 ≃ {m // m ∈ ([] : List (Mark L Y k q))} :=
    ⟨Fin.elim0,fun x => False.elim (List.not_mem_nil x.property),fun i => i.elim0,
      fun x => False.elim (List.not_mem_nil x.property)⟩
  refine ⟨⟨V,Q,0,empty _,Fin.elim0,⟨K,c,top,id,[],.start G id (identityDiffeo K.W)
    (by rw [hG]; exact ra),rfl,empty _,fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0,?_,H,?_,?_⟩⟩
  · intro x y _ hy
    apply ej.injective
    exact (congrFun out y).symm.trans (hy.trans (congrFun right x).symm)
  · intro x
    change w (J.j (c.j (x,unitInterval.symm 0))) = _
    rw [unitInterval.symm_zero,top]
    exact congrFun right x
  · intro x
    change w (J.j (c.j (x,unitInterval.symm 1))) = _
    rw [unitInterval.symm_one,c.base]
    rw [qi]
    exact congrArg w ((J.meet _ _).mpr ⟨x,rfl,rfl⟩).symm

theorem appendFront (restrict : RestrictStep) (hd : 5 ≤ d) (hk : 2 ≤ k) (hq : 2 ≤ q)
    {X : Cobordism A M₀} {f ms} (p : Batch I.outgoing k q X.outgoing f ms)
    (D : Front I X f ms) (a : Framing L k q) (b : Framing M₀ k q)
    (S : Step X.outgoing Z.outgoing b) (base : S.glue.old ∘ X.incoming.map = Z.incoming.map)
    (tr : X.outgoing.map ∘ b.a = f ∘ I.outgoing.map ∘ a.a)
    (ap : ∀ m ∈ ms, Disjoint (range a.a) (range m.1.a)) :
    Nonempty (Front I Z (S.glue.old ∘ f)
      ((a,S.glue.block) :: ms.map (fun m => (m.1,S.glue.old ∘ m.2)))) := by
  obtain ⟨V,J,T,rep,bot,G,g0,g1⟩ := restrict hd hk hq D.join S base
  let w : Wall k q := (⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩,⟨0,by simp⟩)
  have apart (i) := ap _ (D.lo i).property
  have cross (i) : Disjoint (range b.a) (range (D.feet i).a) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact blockMissesFoot p _ (D.lo i).property a (apart i) x (free y)
      ((congrFun tr x).symm.trans ((congrArg X.outgoing.map hy.symm).trans (D.freeEq i y)))
  have entry : D.trace.outgoing.map ∘ b.a = D.pres.j ∘ D.pres.I.outgoing.map ∘ a.a :=
    funext fun z => D.keep _ _ (fun m hm => Set.disjoint_left.mp (ap m hm)
      (mem_range_self z)) (congrFun tr z)
  obtain ⟨Q,keep⟩ := D.pres.append a w apart entry cross (D := V) T bot
  let push : Mark L X.W k q → Mark L Z.W k q := fun m => (m.1,S.glue.old ∘ m.2)
  have ip : Function.Injective push := by
    intro x y e
    exact Prod.ext (show (push x).1 = (push y).1 from congrArg Prod.fst e)
      (funext fun z => S.glue.oldEmb.injective (congrFun (congrArg Prod.snd e) z))
  have ne (m) (hm : m ∈ ms) : (a,S.glue.block) ≠ push m := by
    intro h
    have e : a = m.1 := congrArg Prod.fst h
    exact Set.disjoint_left.mp (ap m hm) (mem_range_self w) ⟨w,by rw [e]⟩
  obtain ⟨l,l0,ls⟩ := consLabels D.lo _ push ip ne
  have leq : (fun i => (l i).val.1) = Fin.cons a (fun i => (D.lo i).val.1) := by
    funext i
    cases i using Fin.cases with
    | zero => rw [l0,Fin.cons_zero]
    | succ i => rw [ls,Fin.cons_succ]
  let feet := (Fin.cons (exchanged T.endMap) (fun i => carry T.endMap (D.feet i) (cross i)) :
    Fin (D.size+1) → Framing N q k)
  let R : Presented V (fun i => (l i).val.1) feet :=
    ⟨Q.I,Q.c,Q.top,Q.j,Q.ms,Q.batch,Q.base,Q.labels,by intro i; exact (Q.foot i).trans (congrFun leq i).symm,Q.freeEq⟩
  obtain ⟨H,h0,h1⟩ := concat
    ⟨S.glue.old ∘ D.track,S.glue.oldEmb.continuous.comp D.track.continuous⟩ G
    (fun x => (congrArg S.glue.old (D.finish x)).trans (g0 x).symm)
  refine ⟨⟨V,J,_,l,feet,R,?_,?_,H,fun x => (h0 x).trans (congrArg S.glue.old (D.start x)),
    fun x => (h1 x).trans (g1 x)⟩⟩
  · intro i z
    unfold feet
    cases i using Fin.cases with
    | zero =>
      rw [l0,Fin.cons_zero,rep]
      exact S.newEnd z
    | succ i =>
      rw [ls,Fin.cons_succ,rep,carry_eq S,D.freeEq]
      rfl
  intro x y miss hy
  have mx (m) (hm : m ∈ ms) : x ∉ range m.1.a :=
    miss _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
  obtain ⟨u,eu⟩ := oldSurvives p x (fun m hm => fun ⟨z,_,ez⟩ => mx m hm ⟨z,ez⟩)
  have hu : u ∈ SurgeryData.complement b := by
    rintro ⟨z,_,rfl⟩
    exact miss _ List.mem_cons_self ⟨z,faceInj _ (batchInj p ((congrFun tr z).symm.trans eu))⟩
  have ey : S.endMap.keep ⟨u,hu⟩ = y := faceInj _
    ((S.oldEnd _).trans ((congrArg S.glue.old eu).trans hy.symm))
  let r := fun (x : L.X) (u : M₀.X) => D.trace.outgoing.map u = D.pres.j (D.pres.I.outgoing.map x)
  exact keep r (fun _ _ h => h) x y ⟨⟨u,hu⟩,D.keep x u mx eu,by rw [rep]; exact ey⟩

theorem front (restrict : RestrictStep) (hd : 5 ≤ d) (hk : 2 ≤ k) (hq : 2 ≤ q)
    (dim : k+q = d+1) {Y : Body.{0} (d+1)} {G : Face Y N} {f ms}
    (P : Batch I.outgoing k q G f ms) :
    ∀ (cp : CompactSpace Y.X) (H : Face Y A) (sep : Disjoint (range H.incl) (range G.incl))
      (cov : range H.incl ∪ range G.incl = univ), f ∘ I.incoming.map = H.map →
      Nonempty (Front I ⟨Y,cp,H,G,sep,cov⟩ f ms) := by
  induction P with
  | @start Y N G f hf hr =>
    intro cp H sep cov bot
    exact startFront (Z := ⟨Y,cp,H,G,sep,cov⟩) hf hr bot
  | @add X M H g ms p Y N G a b S tr ap _ ih =>
    intro cp F sep cov bot
    let Z : Cobordism A N := ⟨Y,cp,F,G,sep,cov⟩
    let R : HandleLayer I.outgoing H k q := ⟨dim,X,H,g,ms,p,id,.skip⟩
    obtain ⟨E,e,dis,all⟩ := cutFace (C := I) (D := Z) (f := g) (g := S.glue.old)
      (layerEnds R) (stepEnds S) bot
    let := I.compact
    let U : Cobordism A M := ⟨X,batchCompact p,E,H,dis,all⟩
    obtain ⟨D⟩ := ih U.compact E dis all e.symm
    exact appendFront (X := U) (Z := Z) restrict hd hk hq p D a b S (by
      change S.glue.old ∘ E.map = F.map
      rw [e]; exact bot) tr ap

theorem dualStart {V : Cobordism L N} {a : Fin 0 → Framing L k q}
    {b : Fin 0 → Framing N q k} (P : Presented V a b) :
    ∃ R : Presented (turn V) b a, ∀ x y, V.outgoing.map y = P.j (P.I.outgoing.map x) →
      V.incoming.map x = R.j (R.I.outgoing.map y) := by
  have emp : P.ms = [] := by
    by_contra ne
    obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ ne
    exact (P.labels.symm ⟨m,hm⟩).elim0
  obtain ⟨hf,hr⟩ := Empty.emptyBatch P.batch emp
  obtain ⟨h,sur⟩ := diffeoProduct (Y := P.I.W) (Z := V.W) hf
  let c : Cylinder V := ⟨P.j ∘ P.c.j,⟨⟨h.1.comp P.c.product.1.1,fun _ m s f x _ =>
    (P.c.product.1.2 _ m s f x rfl).trans (h.2 _ m s (P.c.j ∘ f) x rfl)⟩,
    sur.comp P.c.product.2⟩,fun x => by rw [Function.comp_apply,P.c.base]; exact congrFun P.base x,
    by change range (P.j ∘ (fun x => P.c.j (x,1))) = _
       rw [range_comp,P.c.top,hr,range_comp]⟩
  obtain ⟨u,back⟩ := reverseCylinderWithEnds c
  obtain ⟨K,v,top⟩ := initial N
  obtain ⟨f,hf,eq⟩ := productIdentification (W := K.W) (Y := V.W)
    v.product.1 v.product.2 u.product.1 u.product.2
  have base : f ∘ K.incoming.map = (turn V).incoming.map := by
    funext x
    rw [Function.comp_apply,← v.base,eq,u.base]
  have ran : range (turn V).outgoing.map = range (f ∘ K.outgoing.map) := by
    rw [← u.top]
    exact congrArg range (funext fun x => by rw [Function.comp_apply,← top,eq])
  refine ⟨⟨K,v,top,f,[],.start _ f hf ran,base,⟨Fin.elim0,fun x => False.elim (List.not_mem_nil x.property),fun i => i.elim0,fun x => False.elim (List.not_mem_nil x.property)⟩,
    fun i => i.elim0,fun i => i.elim0⟩,?_⟩
  intro x y hy
  change V.incoming.map x = f (K.outgoing.map y)
  rw [← top,eq]
  apply back
  change V.outgoing.map y = P.j (P.c.j (x,1))
  rw [P.top]; exact hy

theorem splitOfParts (restrict : RestrictStep) (dual : DualBatch) : SplitBatch := by
  intro d k q n A L N I Z _ hd hk hq f ms P dim bot lo
  obtain ⟨D⟩ := front restrict hd hk hq dim P Z.compact Z.incoming Z.separate Z.cover bot
  obtain ⟨R⟩ := dual hd hk hq dim D.pres
  let e := lo.trans D.lo.symm
  have eq (i) : D.lo (e i) = lo i := D.lo.apply_symm_apply _
  refine ⟨⟨D.trace,D.join,D.feet ∘ e,⟨R.I,R.c,R.top,R.j,R.ms,R.batch,R.base,e.trans R.labels,
    fun i => R.foot _,?_⟩,?_,D.track,D.start,D.finish⟩⟩
  · intro i z
    change D.trace.incoming.map ((lo i).val.1.a z) = _
    rw [← eq i]
    exact R.freeEq (e i) z
  · intro i z
    exact (D.freeEq (e i) z).trans (congrArg (fun m => m.val.2 (free z)) (eq i))

end GeometryStep
end IndexGeometry.TOP08.SlideReversal

namespace IndexGeometry.TOP08.SlideReversal.GeometryStep
open IndexGeometry.TOP08.Geometry JointTopology Set LowerBatchPair DualData QuadraticTransport
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.ReorderData.Lower PairedUpperGlue.Prefix
open private consLabels from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LowerBatchPair
variable {d k q n : ℕ} {A L N M : HandleData.Closed.{0} d}

def passes {V : Cobordism L N} {a : Fin n → Framing L k q}
    {b : Fin n → Framing N q k} (P : Presented V a b) (x : L.X) (y : N.X) :=
  V.outgoing.map y = P.j (P.I.outgoing.map x)

/-- Chronological order, recording the two wall parametrizations and the
relation induced by the surviving coordinates at each step. -/
inductive History {d k q : ℕ} {L : HandleData.Closed.{0} d} :
    {n : ℕ} → {N : HandleData.Closed.{0} d} → Cobordism L N →
    (Fin n → Framing L k q) → (Fin n → Framing N q k) → (L.X → N.X → Prop) → Prop
  | start {N : HandleData.Closed.{0} d} {C : Cobordism L N}
      {a : Fin 0 → Framing L k q} {b : Fin 0 → Framing N q k}
      (P : Presented C a b) : History C a b (passes P)
  | add {n N C a b r} (prev : @History d k q L n N C a b r)
      (x : Framing L k q) (dis : ∀ i, Disjoint (range x.a) (range (a i).a))
      {y : Framing N k q} (tr : ∀ z, r (x.a z) (y.a z))
      (miss : ∀ i, Disjoint (range y.a) (range (b i).a))
      {M : HandleData.Closed.{0} d} {D : Cobordism L M} (S : Step C.outgoing D.outgoing y)
      (bot : S.glue.old ∘ C.incoming.map = D.incoming.map) :
      History D (Fin.cons x a) (Fin.cons (exchanged S.endMap)
        (fun i => carry S.endMap (b i) (miss i))) (nextRel r S.endMap)

theorem history {K : Cobordism L L} (c : Cylinder K)
    (top : ∀ x, c.j (x,1) = K.outgoing.map x) (dim : k+q=d+1) (w : Wall k q)
    {Y : Body.{0} (d+1)} {G : Face Y N} {f ms} (P : Batch K.outgoing k q G f ms) :
    ∀ (cp : CompactSpace Y.X) (H : Face Y L) (sep : Disjoint (range H.incl) (range G.incl))
      (cov : range H.incl ∪ range G.incl = univ), f ∘ K.incoming.map = H.map →
      ∃ (m : ℕ) (l : Fin m ≃ {u // u ∈ ms}) (b : Fin m → Framing N q k) (r : L.X → N.X → Prop),
        History ⟨Y,cp,H,G,sep,cov⟩ (fun i => (l i).val.1) b r ∧
        (∀ i z, G.map ((b i).a z) = (l i).val.2 (free z)) ∧
        ∀ x y, (∀ u ∈ ms, x ∉ range u.1.a) → G.map y = f (K.outgoing.map x) → r x y := by
  induction P with
  | @start Y N G f hf hr =>
    intro cp H sep cov bot
    let e : Fin 0 ≃ {m // m ∈ ([] : List (Mark L Y k q))} :=
      ⟨Fin.elim0,fun x => False.elim (List.not_mem_nil x.property),fun i => i.elim0,
        fun x => False.elim (List.not_mem_nil x.property)⟩
    let Q : Presented (⟨Y,cp,H,G,sep,cov⟩ : Cobordism L N) (fun i => (e i).val.1) (Fin.elim0 : Fin 0 → Framing N q k) :=
      ⟨K,c,top,f,[],.start G f hf hr,bot,e,fun _ => rfl,fun i => i.elim0⟩
    exact ⟨0,e,Fin.elim0,passes Q,.start Q,fun i => i.elim0,fun _ _ _ h => h⟩
  | @add X M H g ms p Y N G a b S tr ap _ ih =>
    intro cp F sep cov bot
    let Z : Cobordism L N := ⟨Y,cp,F,G,sep,cov⟩
    let R : HandleLayer K.outgoing H k q := ⟨dim,X,H,g,ms,p,id,.skip⟩
    obtain ⟨E,e,dis,all⟩ := cutFace (C := K) (D := Z) (f := g) (g := S.glue.old)
      (layerEnds R) (stepEnds S) bot
    let := K.compact
    let U : Cobordism L M := ⟨X,batchCompact p,E,H,dis,all⟩
    obtain ⟨m,l,v,r,hist,eq,keep⟩ := ih U.compact E dis all e.symm
    have apart (i) := ap _ (l i).property
    have cross (i) : Disjoint (range b.a) (range (v i).a) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
      exact blockMissesFoot p _ (l i).property a (apart i) x (free y)
        ((congrFun tr x).symm.trans ((congrArg H.map hy.symm).trans (eq i y)))
    have hy (z) : r (a.a z) (b.a z) := keep _ _ (fun u hu =>
      Set.disjoint_left.mp (ap u hu) (mem_range_self z)) (congrFun tr z)
    have hs := hist.add a apart hy cross (D := Z) S (by
      change S.glue.old ∘ E.map = F.map
      rw [e]; exact bot)
    let push : Mark L X k q → Mark L Y k q := fun t => (t.1,S.glue.old ∘ t.2)
    have ip : Function.Injective push := by
      intro x y h
      exact Prod.ext (show (push x).1 = (push y).1 from congrArg Prod.fst h)
        (funext fun z => S.glue.oldEmb.injective (congrFun (congrArg Prod.snd h) z))
    have ne (t) (ht : t ∈ ms) : (a,S.glue.block) ≠ push t := by
      intro h
      have et : a = t.1 := congrArg Prod.fst h
      exact Set.disjoint_left.mp (ap t ht) (mem_range_self w) ⟨w,by rw [et]⟩
    obtain ⟨u,h0,h1⟩ := consLabels l _ push ip ne
    refine ⟨m+1,u,Fin.cons (exchanged S.endMap) (fun i => carry S.endMap (v i) (cross i)),nextRel r S.endMap,?_,?_,?_⟩
    · rw [show (fun i => (u i).val.1) = Fin.cons a (fun i => (l i).val.1) by
        funext i
        cases i using Fin.cases with
        | zero => rw [h0,Fin.cons_zero]
        | succ i => rw [h1,Fin.cons_succ]]
      exact hs
    · intro i z
      cases i using Fin.cases with
      | zero => rw [h0,Fin.cons_zero]; exact S.newEnd z
      | succ i =>
        rw [h1,Fin.cons_succ,carry_eq (C := U) (D := Z) S,eq]
        rfl
    intro x y miss h
    have mx (t) (ht : t ∈ ms) : x ∉ range t.1.a :=
      miss _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
    obtain ⟨z,ez⟩ := oldSurvives p x (fun t ht => fun ⟨s,_,es⟩ => mx t ht ⟨s,es⟩)
    have hz : z ∈ SurgeryData.complement b := by
      rintro ⟨s,_,rfl⟩
      exact miss _ List.mem_cons_self ⟨s,faceInj _ (batchInj p ((congrFun tr s).symm.trans ez))⟩
    exact ⟨⟨z,hz⟩,keep x z mx ez,faceInj G ((S.oldEnd _).trans
      ((congrArg S.glue.old ez).trans h.symm))⟩

open private retop from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedUpperGlue
open Topology
variable {U : Cobordism A L} {V : Cobordism L N} {Z : Cobordism A N}
  {I : Cobordism A A} {v : Framing A k q}
  {a : Fin n → Framing L k q} {b : Fin n → Framing N q k} {r : L.X → N.X → Prop}

theorem emptyMarks {a : Fin 0 → Framing L k q} {b : Fin 0 → Framing N q k}
    (P : Presented V a b) : P.ms = [] := by
  by_contra ne
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ ne
  exact (P.labels.symm ⟨m,hm⟩).elim0

theorem prependStart {a : Fin 0 → Framing L k q} {b : Fin 0 → Framing N q k}
    (P : Presented V a b) (c : Cylinder I) (top : ∀ t, c.j (t,1) = I.outgoing.map t)
    (S : Step I.outgoing U.outgoing v) (base : S.glue.old ∘ I.incoming.map = U.incoming.map)
    (J : Join U V Z) (u : Fin 0 → Framing A k q) :
    ∃ (w : Framing N q k) (Q : Presented Z (Fin.cons v u) (Fin.cons w b)),
      (∀ x t y, Through S.endMap x t → passes P t y → passes Q x y) ∧
      ∀ z y, passes P (S.endMap.insert z) y → w.a z = y := by
  obtain ⟨hf,hr⟩ := Empty.emptyBatch P.batch (emptyMarks P)
  obtain ⟨g,hg,out,bot⟩ := absorbStart P.c P.top J hf hr P.base
  obtain ⟨pg,_⟩ := diffeoProduct (Y := U.W) (Z := Z.W) hg
  have ran : range (g ∘ U.outgoing.map) = range Z.outgoing.map := by
    rw [out,J.top,range_comp,range_comp J.j V.outgoing.map,hr]
  obtain ⟨G,e,sep,cov⟩ := retop Z (g ∘ U.outgoing.map)
    (pg.1.isEmbedding.comp (faceEmbedding U.outgoing)) (fun z m s p t ht =>
      (facePlots U.outgoing z m s p t ht).trans
        (pg.2 _ m s _ t (congrArg U.outgoing.map ht))) ran
  obtain ⟨T,eo,eb,_⟩ := retargetStep (J := G) S hg e.symm
  let p : Batch I.outgoing k q G T.glue.old [(v,T.glue.block)] :=
    .add (.start _ id (identityDiffeo _) rfl) v v T rfl (by simp) (by simp)
  obtain ⟨p'⟩ := remarkBatch (J := Z.outgoing) p (by rw [e,ran])
  obtain ⟨h,ph,sh,eh⟩ := startPatch (F := U.outgoing) (G := Z.outgoing) hg ran.symm
  let w : Framing N q k := ⟨(exchanged S.endMap).dim,h ∘ S.endMap.insert,
    ph.1.isEmbedding.comp S.endMap.inserted,fun z m s p t ht =>
      (S.endMap.insertSmooth z m s p t ht).trans (ph.2 _ m s _ t (congrArg S.endMap.insert ht))⟩
  let l : Fin 1 ≃ {m // m ∈ [(v,T.glue.block)]} :=
    ⟨fun _ => ⟨_,List.mem_singleton_self _⟩,fun _ => 0,fun i => Subsingleton.elim _ _,
      fun m => Subtype.ext (List.mem_singleton.mp m.property).symm⟩
  have eq (x y) (hy : passes P x y) : g (U.outgoing.map x) = Z.outgoing.map y :=
    (congrFun out x).trans ((congrArg J.j hy.symm).trans (congrFun J.top y).symm)
  refine ⟨w,⟨I,c,top,_,_,p',?_,l,?_,?_⟩,?_,?_⟩
  · rw [eo,Function.comp_assoc,base,bot]
  · intro i; have : i = 0 := (by omega); subst i; rw [Fin.cons_zero]; rfl
  · intro i z; have : i = 0 := (by omega); subst i; rw [Fin.cons_zero]
    change Z.outgoing.map (h (S.endMap.insert z)) = T.glue.block _
    rw [eb,Function.comp_apply,← S.newEnd]
    exact congrFun eh _
  · rintro _ _ y ⟨z,rfl,rfl⟩ hy
    change Z.outgoing.map y = T.glue.old (I.outgoing.map z.val)
    rw [eo,Function.comp_apply,← S.oldEnd]
    exact (eq _ _ hy).symm
  · intro z y hy
    exact faceInj Z.outgoing ((congrFun eh _).trans (eq _ _ hy))

def reindex {m : ℕ} {a' : Fin m → Framing L k q} {b' : Fin m → Framing N q k}
    (P : Presented V a b) (e : Fin m ≃ Fin n)
    (ha : ∀ i, a (e i) = a' i) (hb : ∀ i z, (b (e i)).a z = (b' i).a z) :
    Presented V a' b' :=
  ⟨P.I,P.c,P.top,P.j,P.ms,P.batch,P.base,e.trans P.labels,
    fun i => (P.foot _).trans (ha i),fun i z => (congrArg V.outgoing.map (hb i z).symm).trans
      (P.freeEq _ z)⟩

def exchangeFirst (n : ℕ) : Equiv.Perm (Fin (n+2)) :=
  Equiv.swap 0 (Fin.succ 0)

@[simp] theorem exchangeFirst_zero : exchangeFirst n 0 = Fin.succ 0 := Equiv.swap_apply_left ..
@[simp] theorem exchangeFirst_one : exchangeFirst n (Fin.succ 0) = 0 := Equiv.swap_apply_right ..
@[simp] theorem exchangeFirst_num : exchangeFirst n 1 = 0 := exchangeFirst_one
@[simp] theorem exchangeFirst_tail (i : Fin n) : exchangeFirst n i.succ.succ = i.succ.succ :=
  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => i.succ_ne_zero (Fin.succ_injective _ h))

theorem liftDisjoint {x y : Framing L k q} {u t : Framing A k q}
    {R : Replacement v L} (hx : ∀ z, Through R (u.a z) (x.a z))
    (hy : ∀ z, Through R (t.a z) (y.a z))
    (h : Disjoint (range x.a) (range y.a)) : Disjoint (range u.a) (range t.a) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ ⟨s,hs⟩
  obtain ⟨i,hi,ei⟩ := hx z
  obtain ⟨j,hj,ej⟩ := hy s
  have e : j = i := Subtype.ext (hj.trans (hs.trans hi.symm))
  exact Set.disjoint_left.mp h (mem_range_self z) ⟨s,ej.symm.trans ((congrArg R.keep e).trans ei)⟩

theorem transportedMiss (P : Presented V a b) (x : Framing L k q) (y : Framing N k q)
    (dis : ∀ i, Disjoint (range x.a) (range (a i).a))
    (tr : ∀ z, passes P (x.a z) (y.a z)) :
    ∀ i, Disjoint (range y.a) (range (b i).a) := by
  obtain ⟨u,eq,miss⟩ := P.transport x dis
  have e : y.a = u.a := funext fun z => faceInj V.outgoing ((tr z).trans (congrFun eq z).symm)
  rw [e]; exact miss

theorem History.prepend (p : History V a b r) (point : Wall k q)
    (c : Cylinder I) (top : ∀ t, c.j (t,1) = I.outgoing.map t)
    (S : Step I.outgoing U.outgoing v) (base : S.glue.old ∘ I.incoming.map = U.incoming.map)
    (J : Join U V Z) (u : Fin n → Framing A k q)
    (apart : ∀ i, Disjoint (range v.a) (range (u i).a))
    (move : ∀ i z, Through S.endMap ((u i).a z) ((a i).a z)) :
    ∃ (w : Framing N q k) (Q : Presented Z (Fin.cons v u) (Fin.cons w b)),
      (∀ x t y, Through S.endMap x t → r t y → passes Q x y) ∧
      ∀ z y, r (S.endMap.insert z) y → w.a z = y := by
  induction p with
  | start P => exact prependStart P c top S base J u
  | @add n N C a b r p x dis y tr miss M D T bot ih =>
    obtain ⟨W,K,R,eq,fix⟩ := J.peel T bot
    let tail := fun i : Fin n => u i.succ
    obtain ⟨w,Q,hQ,hw⟩ := ih K tail (fun i => apart i.succ)
      (fun i z => by simpa [tail] using move i.succ z)
    have m0 (z) : Through S.endMap ((u 0).a z) (x.a z) := by simpa using move 0 z
    have h : ∀ i, Disjoint (range (u 0).a)
        (range ((Fin.cons v tail : Fin (n+1) → Framing A k q) i).a) := by
      intro i
      cases i using Fin.cases with
      | zero => simpa using (apart 0).symm
      | succ i =>
        rw [Fin.cons_succ]
        exact liftDisjoint m0 (fun z => by simpa [tail] using move i.succ z) (dis i)
    have hy (z) := hQ _ _ _ (m0 z) (tr z)
    have cross := transportedMiss Q _ _ h hy
    obtain ⟨E,hE⟩ := Q.append (u 0) point h (funext hy) cross (D := Z) R fix
    have dw : Disjoint (range y.a) (range w.a) := by simpa using cross 0
    let w' := carry T.endMap w dw
    let b' : Fin (n+1) → Framing M q k := Fin.cons (exchanged T.endMap)
      (fun i => carry T.endMap (b i) (miss i))
    have ha : ∀ i, (Fin.cons (u 0) (Fin.cons v tail) : Fin (n+2) → Framing A k q)
        (exchangeFirst n i) = (Fin.cons v u : Fin (n+2) → Framing A k q) i := by
      intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => cases i using Fin.cases <;> simp [tail]
    have hb : ∀ i z, ((Fin.cons (exchanged R.endMap)
        (fun j => carry R.endMap ((Fin.cons w b : Fin (n+1) → Framing N q k) j) (cross j)) :
          Fin (n+2) → Framing M q k) (exchangeFirst n i)).a z =
          ((Fin.cons w' b' : Fin (n+2) → Framing M q k) i).a z := by
      intro i z
      cases i using Fin.cases with
      | zero => simp [eq,w']
      | succ i => cases i using Fin.cases <;> simp [eq,b']
    refine ⟨w',reindex E (exchangeFirst n) ha hb,?_,?_⟩
    · rintro x t _ ht ⟨z,hz,rfl⟩
      exact hE (passes Q) (fun _ _ h => h) x _ ⟨z,hQ x t _ ht hz,by rw [eq]⟩
    · rintro z _ ⟨s,hs,rfl⟩
      apply faceInj D.outgoing
      unfold w'
      rw [carry_eq T,hw _ _ hs,T.oldEnd]

theorem ordered (P : Presented V a b) (dim : k+q=d+1) (point : Wall k q) :
    ∃ (m : ℕ) (e : Fin m ≃ Fin n) (r : L.X → N.X → Prop), History V (a ∘ e) (b ∘ e) r ∧
      ∀ x y, (∀ i, x ∉ range (a i).a) → passes P x y → r x y := by
  obtain ⟨m,l,v,r,h,eq,keep⟩ := history P.c P.top dim point P.batch V.compact V.incoming
    V.separate V.cover P.base
  let e := l.trans P.labels.symm
  have he (i) : P.labels (e i) = l i := P.labels.apply_symm_apply _
  have ha : a ∘ e = fun i => (l i).val.1 := by
    funext i
    rw [Function.comp_apply,← P.foot,he]
  have hb : b ∘ e = v := by
    funext i
    have t : (b (e i)).a = (v i).a := by
      funext z
      apply faceInj V.outgoing
      rw [P.freeEq,he,eq]
    change b (e i) = v i
    generalize b (e i) = u, v i = w at *
    cases u; cases w; congr
  refine ⟨m,e,r,by rw [ha,hb]; exact h,?_⟩
  intro x y miss hp
  apply keep x y _ hp
  intro t ht
  obtain ⟨i,hi⟩ := P.labels.surjective ⟨t,ht⟩
  have hn := miss i
  rw [← P.foot,hi] at hn
  exact hn

def extendOrder {m : ℕ} (e : Fin n ≃ Fin m) : Fin (n+1) ≃ Fin (m+1) where
  toFun := Fin.cons 0 (fun i => (e i).succ)
  invFun := Fin.cons 0 (fun i => (e.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

def exterior (a : Fin n → Framing L k q) (x : L.X) := ∀ i, x ∉ range (a i).a

theorem prependPresented (P : Presented V a b) (point : Wall k q)
    (c : Cylinder I) (top : ∀ t, c.j (t,1) = I.outgoing.map t)
    (S : Step I.outgoing U.outgoing v) (base : S.glue.old ∘ I.incoming.map = U.incoming.map)
    (J : Join U V Z) (u : Fin n → Framing A k q)
    (apart : ∀ i, Disjoint (range v.a) (range (u i).a))
    (move : ∀ i z, Through S.endMap ((u i).a z) ((a i).a z)) :
    ∃ (w : Framing N q k) (Q : Presented Z (Fin.cons v u) (Fin.cons w b)),
      (∀ x t y, Through S.endMap x t → exterior a t → passes P t y → passes Q x y) ∧
      ∀ z y, exterior a (S.endMap.insert z) → passes P (S.endMap.insert z) y → w.a z = y := by
  obtain ⟨m,e,r,h,keep⟩ := ordered P v.dim point
  obtain ⟨w,Q,hq,hw⟩ := h.prepend point c top S base J (u ∘ e) (fun i => apart _)
    (fun i => move _)
  refine ⟨w,reindex Q (extendOrder e.symm) ?_ ?_,fun x t y ht he hp =>
    hq x t y ht (keep _ _ he hp),fun z y he hp => hw z y (keep _ _ he hp)⟩
  · intro i; cases i using Fin.cases <;> simp [extendOrder]
  · intro i z; cases i using Fin.cases <;> simp [extendOrder]

theorem History.dualize (p : History V a b r) (restrict : RestrictStep)
    (hd : 5 ≤ d) (hk : 2 ≤ k) (hq : 2 ≤ q) (point : Wall q k) :
    ∃ Q : Presented (turn V) b a, ∀ x y, exterior b y → r x y → passes Q y x := by
  induction p with
  | start P =>
    obtain ⟨R,h⟩ := dualStart P
    exact ⟨R,fun x y _ => h x y⟩
  | @add n N C a b r p x dis y tr miss M D S bot ih =>
    obtain ⟨P,hp⟩ := ih
    obtain ⟨U,J,I,c,T,top,base,rest⟩ := isolate (I := C) (Z := D) restrict hd hk hq S bot
    let u := fun i => carry S.endMap (b i) (miss i)
    have back (i) := carriedBack S.endMap T.endMap rest (b i) (miss i)
    obtain ⟨w,Q,hQ,hw⟩ := prependPresented P point c top (U := turn U) T base J.reverse u
      (fun i => (back i).1) (fun i => (back i).2)
    have ext (z) : exterior b (y.a z) :=
      fun i => Set.disjoint_left.mp (miss i) (mem_range_self z)
    have ew (z) : w.a z = x.a z := by
      apply hw z
      · rw [rest.1]; exact ext z
      · rw [rest.1]; exact hp _ _ (ext z) (tr z)
    refine ⟨reindex Q (Equiv.refl _) (fun _ => rfl) ?_,?_⟩
    · intro i z
      cases i using Fin.cases with
      | zero => simpa using ew z
      | succ i => simp
    · rintro t _ he ⟨s,hs,rfl⟩
      have ex : exterior b s.val := by
        intro i
        rintro ⟨z,hz⟩
        have hi := he i.succ
        rw [Fin.cons_succ] at hi
        apply hi
        refine ⟨z,faceInj D.outgoing ?_⟩
        rw [carry_eq (C := C) (D := D) S,hz,S.oldEnd]
      obtain ⟨hs',es⟩ := rest.2 s
      exact hQ _ _ _ ⟨⟨_,hs'⟩,rfl,es⟩ ex (hp _ _ ex hs)

theorem dualBatchOfRestriction (restrict : RestrictStep) : DualBatch := by
  intro d k q n L N V a b hd hk hq dim P
  let pt (i j : ℕ) (hi : 2 ≤ i) : Wall i j :=
    (⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩,⟨0,by simp⟩)
  obtain ⟨m,e,r,h,_⟩ := ordered P dim (pt k q hk)
  obtain ⟨Q,_⟩ := h.dualize restrict hd hk hq (pt q k hq)
  exact ⟨reindex Q e.symm (by simp) (by simp)⟩

theorem fromRestriction (restrict : RestrictStep) : SlideReversalSpec.statement :=
  reduction (splitOfParts restrict (dualBatchOfRestriction restrict))


open SmoothManifolds JointTopology.ReorderData
open private invariantRegion correctedOn from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedStripInterchange

section Localize
variable {X : Cobordism A M} {a₀ : Framing M k q}

theorem panelTrack (S : Step X.outgoing Z.outgoing a₀) {r δ : ℝ}
    (m : PanelMotion k q S.glue.rounding.radius r δ) (path : PanelPath m)
    (f : X.W.X ≃ₜ X.W.X)
    (onL : ∀ x, f (S.glue.rounding.left x) = S.glue.rounding.left (m.l x))
    (away : ∀ x ∉ range S.glue.rounding.left, f x = x) :
    ∃ H : C(unitInterval × X.W.X,X.W.X), (∀ x, H (0,x) = x) ∧ ∀ x, H (1,x) = f x := by
  let R := S.glue.rounding
  let := X.W.smooth.topologicalManifold.hausdorff
  let := Compression.compactSphere k
  let := Compression.compactSphere q
  obtain ⟨l,_,⟨e,he,_⟩,_,l0,_,l1,_,⟨ε,b,_,_,hb,fix⟩,_⟩ := path
  let B := Rim k q × leftHalf R.radius
  let g : C(unitInterval × B,B) := ⟨fun p => (e (p.1.val,p.2)).2,by fun_prop⟩
  have eg (t x) : g (t,x) = l t.val x := congrArg Prod.snd (he (t.val,x))
  have cp := (isCompact_univ : IsCompact (univ : Set (Rim k q))).prod
    ((Compression.left R.radius).compact hb)
  obtain ⟨H,onR,off⟩ := Position.patch R.left R.leftProduct.1 g cp (by
    intro t x hx
    rw [eg]
    exact (fix _).1 x (.inr (le_of_not_ge fun h => hx ⟨mem_univ _,h⟩)))
  refine ⟨H,?_,?_⟩
  · intro x
    by_cases h : x ∈ range R.left
    · obtain ⟨p,rfl⟩ := h
      rw [onR,eg,show (0 : unitInterval).val = 0 from rfl,l0]; rfl
    exact off _ _ h
  · intro x
    by_cases h : x ∈ range R.left
    · obtain ⟨p,rfl⟩ := h
      rw [onR,eg,show (1 : unitInterval).val = 1 from rfl,l1]
      exact (onL _).symm
    exact (off _ _ h).trans (away _ h).symm

/-- Compress the rounding while tracking the inclusion of the entire old body. -/
theorem shrinkTracked (hk : 2 ≤ k) (hq : 2 ≤ q) (S : Step X.outgoing Z.outgoing a₀)
    (base : S.glue.old ∘ X.incoming.map = Z.incoming.map)
    {B : Set X.W.X} (cb : IsCompact B) (miss : Disjoint B (range (X.outgoing.map ∘ a₀.a))) :
    ∃ (T : Step X.outgoing Z.outgoing a₀), T.endMap = S.endMap ∧
      T.glue.old ∘ X.incoming.map = Z.incoming.map ∧
      Disjoint (T.glue.old '' B) (range T.glue.rounding.chart) ∧
      ∃ H : C(X.W.X × unitInterval,Z.W.X), (∀ x, H (x,0) = S.glue.old x) ∧
        ∀ x, H (x,1) = T.glue.old x := by
  let R := S.glue.rounding
  let := Z.W.smooth.topologicalManifold.hausdorff
  let := X.W.smooth.topologicalManifold.hausdorff
  let := X.compact
  have safe : range (id ∘ S.glue.block) ⊆ (S.glue.old '' B)ᶜ := by
    rintro _ ⟨p,rfl⟩ ⟨x,hx,e⟩
    obtain ⟨z,hz,_⟩ := (S.glue.meet _ _).mp e
    exact Set.disjoint_left.mp miss hx ⟨z,hz⟩
  obtain ⟨δ,pos,sm,sq⟩ := smallSquares S.glue continuous_id
    (cb.image S.glue.oldEmb.continuous).isClosed.isOpen_compl safe
  obtain ⟨r,lo,hi,D,zone,left,_⟩ := trimRounding R
  obtain ⟨m,path⟩ := panelMotionExists (k := k) (q := q) pos (sm.trans lo) hi
  obtain ⟨φ,kl,ko,il,io⟩ := panelTrace (by omega : 1 ≤ k)
    (by have := a₀.dim; omega : k < d) a₀.dim S pos sm lo hi m path
  obtain ⟨t,st,onG,still,H,h0,h1⟩ := Position.extend Z φ
  have st' : openProduct (charts Z.W.smooth) (charts Z.W.smooth) t :=
    inverseProduct (diffeoProduct (Y := Z.W) (Z := Z.W) st).1
  have act {x y} (h : ∃ z, Z.outgoing.map z = x ∧ Z.outgoing.map (φ.act 1 z) = y) :
      t x = y := by
    obtain ⟨z,rfl,rfl⟩ := h
    exact onG z
  obtain ⟨_,cl,fl⟩ := m.kl
  obtain ⟨_,ch,fh⟩ := m.kh
  obtain ⟨f,sf,lf,fo⟩ := extendMotion (chartGerms X.W) R.leftProduct m.l m.sl cl fl
  obtain ⟨g,sg,rg,go⟩ := extendMotion handleGerms R.rightProduct m.h m.sh ch fh
  obtain ⟨e,edge⟩ := wallAction g (invariantRegion g rg go (· ∈ range wall)
    (fun p => by rw [R.rightWall,R.rightWall,m.side]))
  have other (x) (hx : x ∈ JointTopology.boundary X.W.smooth) (ha : x ∉ range X.outgoing.map) :
      t (S.glue.old (f.symm x)) = S.glue.old x := by
    have h : x ∉ range R.left := by
      rintro ⟨p,rfl⟩
      exact ha (leftBoundary S p hx)
    have inside : (⟨x,hx⟩ : JointTopology.boundary X.W.smooth) ∈
        range X.incoming.incl ∪ range X.outgoing.incl := X.cover.symm ▸ mem_univ _
    rw [f.symm_apply_eq.mpr (fo _ h).symm]
    rcases inside with ⟨z,hz⟩|⟨z,hz⟩
    · rw [← show X.incoming.map z = x from congrArg Subtype.val hz,show S.glue.old (X.incoming.map z) = Z.incoming.map z from congrFun base z]
      exact (congrArg t (still z).symm).trans (t.apply_symm_apply _)
    · exact (ha ⟨z,congrArg Subtype.val hz⟩).elim
  let c : SeamChange S := {
    base := f, disk := g, target := t, edge := e
    baseSmooth := sf, diskSmooth := sg, targetSmooth := st'
    baseEdge := fun z => S.glue.oldEmb.injective
      ((coordinatedWall (@wallInRight) S m f g lf fo rg go z).trans
        ((congrArg S.glue.block (edge z)).trans ((S.glue.meet _ _).mpr ⟨e z,rfl,rfl⟩).symm))
    diskEdge := edge
    boundaryMap := invariantRegion f lf fo (· ∈ JointTopology.boundary X.W.smooth)
      (fun p => by rw [R.leftFace,R.leftFace,m.face])
    freeMap := invariantRegion g rg go (· ∈ freeFace k q)
      (fun p => by rw [R.rightFree,R.rightFree,m.top])
    center := by
      intro z
      let p : Rim k q × quadrant R.radius :=
        (z,⟨(0,0),by simp [quadrant,square,R.pos.trans R.small]⟩)
      exact (congrArg g (R.center p rfl)).symm.trans
        ((rg p).trans ((congrArg R.right (m.center p rfl)).trans (R.center p rfl)))
    keep := fun x => correctedOn f lf fo (x := X.outgoing.map x.val)
      (fun u => t (S.glue.old u) = S.glue.old (X.outgoing.map x.val))
      (fun p hp => (act (kl x p hp)).trans (congrArg S.glue.old hp)) (fun h => act (ko x h))
    insert := fun x => correctedOn g rg go (x := free x)
      (fun u => t (S.glue.block u) = S.glue.block (free x))
      (fun p hp => (act (il x p hp)).trans (congrArg S.glue.block hp)) (fun h => act (io x h))
    off := other }
  let T := c.transport D zone
  refine ⟨T,rfl,funext fun x => (other _ (X.incoming.incl x).property
    (separateEnds X x)).trans (congrFun base x),?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨p,hp⟩
    rcases chartPieces T p with ⟨z,hz⟩|⟨z,hz⟩
    · have e₁ : f (D.left z) = x := T.glue.oldEmb.injective (hz.symm.trans hp)
      obtain ⟨u,hu,hit⟩ := left z
      have e₂ := (lf u).symm.trans ((congrArg f hu.symm).trans e₁)
      let v := m.l u
      exact sq v.1 ⟨v.2.val,v.2.property.1,Or.inl v.2.property.2⟩ (m.leftSmall u hit)
        ⟨x,hx,(congrArg S.glue.old e₂.symm).trans (R.oldChart v)⟩
    · obtain ⟨u,hu,_⟩ := (T.glue.meet _ _).mp (hp.symm.trans hz)
      exact Set.disjoint_left.mp miss hx ⟨u,hu⟩
  · obtain ⟨G,g0,g1⟩ := panelTrack S m path f lf fo
    let A : C(X.W.X × unitInterval,Z.W.X) :=
      ⟨fun p => S.glue.old (G (unitInterval.symm p.2,f.symm p.1)),
        S.glue.oldEmb.continuous.comp (G.continuous.comp (by fun_prop))⟩
    let B : C(X.W.X × unitInterval,Z.W.X) :=
      ⟨fun p => H (unitInterval.symm p.2,T.glue.old p.1),
        H.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
          (T.glue.oldEmb.continuous.comp continuous_fst))⟩
    obtain ⟨P,p0,p1⟩ := concat A B (by
      intro x
      change S.glue.old (G (unitInterval.symm 1,f.symm x)) =
        H (unitInterval.symm 0,t (S.glue.old (f.symm x)))
      rw [unitInterval.symm_one,unitInterval.symm_zero,g0,h1,t.symm_apply_apply])
    refine ⟨P,fun x => (p0 x).trans ?_,fun x => (p1 x).trans ?_⟩
    · change S.glue.old (G (unitInterval.symm 0,f.symm x)) = _
      rw [unitInterval.symm_zero,g1,f.apply_symm_apply]
    · change H (unitInterval.symm 1,T.glue.old x) = _
      rw [unitInterval.symm_one,h0]

end Localize


section Cut
open Filter
variable {X : Cobordism A M} {V₁ : Cobordism L M} {I₁ : Cobordism A L}
  {a₁ : Framing M k q} (J : Join I₁ V₁ X) (S : Step X.outgoing Z.outgoing a₁)

open private diskCompact from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIsolateLower
open private testChart from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LowerBatchPair
def unsafeSet : Set Z.W.X := range S.glue.block ∪ closure S.glue.rounding.zone

theorem unsafeClosed : IsClosed (unsafeSet S) := by
  let := Z.W.smooth.topologicalManifold.hausdorff
  let := diskCompact k
  let := diskCompact q
  exact (isCompact_range S.glue.blockEmb.continuous).isClosed.union isClosed_closure

theorem oldRegular (x) (h : S.glue.old x ∉ unsafeSet S) :
    x ∈ regularPart X.W Z.W S.glue.old := by
  refine ⟨Filter.mem_of_superset ((unsafeClosed S).isOpen_compl.mem_nhds h)
    (fun _ hy => oldRange S.glue.toPushout (fun hit => hy (.inl hit))),
    S.glue.original _ (fun hz => h (.inr (subset_closure hz))) ?_⟩
  rintro ⟨w,rfl⟩
  exact h (.inl ⟨wall w,((S.glue.meet _ _).mpr ⟨w,rfl,rfl⟩).symm⟩)

def leftImage : Set Z.W.X := range (S.glue.old ∘ J.i)

theorem leftClosed : IsClosed (leftImage J S) := by
  let := I₁.compact
  let := Z.W.smooth.topologicalManifold.hausdorff
  exact (isCompact_range (S.glue.oldEmb.continuous.comp (show Continuous J.i from J.reverse.emb.continuous))).isClosed

theorem disjointTop : Disjoint (range J.i) (range X.outgoing.map) := by
  rw [J.top]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  obtain ⟨z,_,e⟩ := (J.meet _ _).mp h.symm
  exact separateEnds V₁ z ⟨y,e.symm⟩

def Clean := Disjoint (leftImage J S) (range S.glue.rounding.chart)

theorem disjointBlock : Disjoint (leftImage J S) (range S.glue.block) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  obtain ⟨z,e,_⟩ := (S.glue.meet _ _).mp h.symm
  exact Set.disjoint_left.mp (disjointTop J) (mem_range_self x) ⟨_,e⟩

theorem cleanOff (h : Clean J S) : Disjoint (leftImage J S) (unsafeSet S) :=
  Set.disjoint_union_right.mpr ⟨disjointBlock J S,
    Disjoint.mono_right (RelativeTrace.Graph.closure_zone_subset S.glue.rounding) h⟩

theorem onRight (x) (hx : x ∉ range J.i) : x ∈ range J.j := by
  obtain ⟨p,hp⟩ := J.sur x
  cases p with
  | inl t => exact (hx ⟨_,hp⟩).elim
  | inr t => exact ⟨_,hp⟩

/-- The right piece inherits the original atlas near the cut and the final
atlas away from the cut. Both comparisons hold on the overlap. -/
structure Piece where
  W : Body.{0} (d+1)
  cp : CompactSpace W.X
  P : Pushout V₁.W W (V₁.outgoing.map ∘ a₁.a)
  e : W.X → Z.W.X
  emb : IsEmbedding e
  old : ∀ x, e (P.old x) = S.glue.old (J.j x)
  block : ∀ x, e (P.block x) = S.glue.block x
  covers : ∀ y, y ∉ leftImage J S → y ∈ range e
  localOld : ∀ x, S.glue.old (J.j x) ∉ unsafeSet S → RegularNear V₁.W W P.old x
  localEnd : ∀ y, e y ∉ leftImage J S → RegularNear W Z.W e y

theorem buildPiece (h : Clean J S) (w : Wall k q) : Nonempty (Piece J S) := by
  let := Z.W.smooth.topologicalManifold.hausdorff
  let := Z.W.smooth.topologicalManifold.secondCountable
  let := V₁.compact
  let := diskCompact k
  let := diskCompact q
  let j := S.glue.old ∘ J.j
  let E := range j ∪ range S.glue.block
  let e : E → Z.W.X := Subtype.val
  let i : V₁.W.X → E := fun x => ⟨j x,.inl (mem_range_self x)⟩
  let g : Handle k q → E := fun x => ⟨S.glue.block x,.inr (mem_range_self x)⟩
  have ej := S.glue.oldEmb.comp J.emb
  have ee : IsEmbedding e := IsEmbedding.subtypeVal
  have ei : IsEmbedding i := ee.of_comp_iff.mp ej
  have eg : IsEmbedding g := ee.of_comp_iff.mp S.glue.blockEmb
  let : Nonempty V₁.W.X := ⟨V₁.outgoing.map (a₁.a w)⟩
  let : Nonempty E := ⟨g (wall w)⟩
  let : CompactSpace E := isCompact_iff_compactSpace.mp ((isCompact_range ej.continuous).union
    (isCompact_range S.glue.blockEmb.continuous))
  have cover : (leftImage J S)ᶜ ⊆ range e := by
    intro y hy
    by_cases hb : y ∈ range S.glue.block
    · exact ⟨⟨y,.inr hb⟩,rfl⟩
    obtain ⟨x,rfl⟩ := oldRange S.glue.toPushout hb
    obtain ⟨z,rfl⟩ := onRight J x (by
      rintro ⟨z,rfl⟩
      exact hy (mem_range_self z))
    exact ⟨i z,rfl⟩
  let O := j ⁻¹' (unsafeSet S)ᶜ
  let D := e ⁻¹' (leftImage J S)ᶜ
  have o := (unsafeClosed S).isOpen_compl
  have u := (leftClosed J S).isOpen_compl
  have ho : IsOpen O := o.preimage ej.continuous
  have hd : IsOpen D := u.preimage ee.continuous
  have oi : i '' O = e ⁻¹' (unsafeSet S)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro hx
      obtain ⟨y,hy⟩ := x.property.resolve_right (fun hb => hx (.inl hb))
      exact ⟨y,show j y ∉ unsafeSet S by rw [hy]; exact hx,Subtype.ext hy⟩
  have de : e '' D = (leftImage J S)ᶜ := image_preimage_eq_of_subset cover
  have op : IsOpen (i '' O) := oi.symm ▸ o.preimage ee.continuous
  have od : IsOpen (e '' D) := de.symm ▸ u
  have cov (x : E) : x ∈ i '' O ∨ x ∈ D := by
    rw [oi]
    by_cases m : e x ∈ leftImage J S
    · exact .inl (Set.disjoint_left.mp (cleanOff J S h) m)
    exact .inr m
  obtain ⟨atlas,l,t⟩ := subbodyAtlas (U := V₁.W) (T := Z.W) ei ee ho hd op od cov
    (fun z hz _ n s p x hx => (J.jp z n s p x hx).trans
      ((oldRegular S (J.j z) hz).2 n s _ x (congrArg J.j hx)))
  let B : Body.{0} (d+1) := ⟨E,.halfSpace,atlas⟩
  have meet (x p) : i x = g p ↔ ∃ z, (V₁.outgoing.map ∘ a₁.a) z = x ∧ wall z = p := by
    rw [← ee.injective.eq_iff]
    change S.glue.old (J.j x) = S.glue.block p ↔ _
    rw [S.glue.meet,J.top]
    simp only [Function.comp_apply,J.emb.injective.eq_iff]
  have sur : Function.Surjective (Sum.elim i g) := by
    intro x
    rcases x.property with ⟨z,hz⟩|⟨p,hp⟩
    · exact ⟨.inl z,Subtype.ext hz⟩
    · exact ⟨.inr p,Subtype.ext hp⟩
  let P : Pushout V₁.W B (V₁.outgoing.map ∘ a₁.a) :=
    ⟨i,g,ei,eg,meet,IsQuotientMap.of_surjective_continuous sur
      (continuous_sum_dom.mpr ⟨ei.continuous,eg.continuous⟩)⟩
  refine ⟨⟨B,‹CompactSpace E›,P,e,ee,fun _ => rfl,fun _ => rfl,
    fun _ hx => cover hx,?_,?_⟩⟩
  · intro x hx
    refine ⟨ei,Filter.mem_of_superset (ho.mem_nhds (show x ∈ O from hx)) ?_⟩
    exact fun z hz => ⟨Filter.mem_of_superset (op.mem_nhds (mem_image_of_mem i hz))
      (image_subset_range _ _),l z hz⟩
  · intro y hy
    refine ⟨ee,Filter.mem_of_superset (hd.mem_nhds (show y ∈ D from hy)) ?_⟩
    exact fun z hz => ⟨Filter.mem_of_superset (od.mem_nhds (mem_image_of_mem e hz))
      (image_subset_range _ _),t z hz⟩


variable {J S} (D : Piece J S)

theorem Piece.meet (x y) : S.glue.old (J.i x) = D.e y ↔
    ∃ z, I₁.outgoing.map z = x ∧ D.P.old (V₁.incoming.map z) = y := by
  constructor
  · intro he
    obtain ⟨t,rfl⟩ := D.P.quotientMap.surjective y
    cases t with
    | inl u =>
      change S.glue.old (J.i x) = D.e (D.P.old u) at he
      rw [D.old] at he
      obtain ⟨z,hz,ez⟩ := (J.meet _ _).mp (S.glue.oldEmb.injective he)
      exact ⟨z,hz,congrArg D.P.old ez⟩
    | inr p =>
      exact (Set.disjoint_left.mp (disjointBlock J S) (mem_range_self x)
        ⟨p,(D.block p).symm.trans he.symm⟩).elim
  · rintro ⟨z,rfl,rfl⟩
    rw [D.old,(J.meet _ _).mpr ⟨z,rfl,rfl⟩]

theorem Piece.matches (clean : Clean J S) (y) :
    matchesAt (charts D.W.smooth) (charts Z.W.smooth) D.e y := by
  by_cases h : D.e y ∈ leftImage J S
  · have safe := Set.disjoint_left.mp (cleanOff J S clean) h
    obtain ⟨x,hx⟩ := h
    obtain ⟨z,_,rfl⟩ := (D.meet x y).mp hx
    rw [D.old] at safe
    have reg := mem_of_mem_nhds (D.localOld _ safe).2
    apply testChart (W := D.W) (Y := Z.W) D.emb _ reg.1
    intro n s u t ht
    have eq : D.e ∘ D.P.old = S.glue.old ∘ J.j := funext D.old
    rw [← Function.comp_assoc,eq,Function.comp_assoc]
    have h := D.P.oldEmb.injective ht
    exact (reg.2 n s u t h).symm.trans ((J.jp _ n s u t h).trans
      ((oldRegular S _ safe).2 n s _ t (congrArg J.j h)))
  exact (mem_of_mem_nhds (D.localEnd y h).2).2

theorem Piece.round (clean : Clean J S) :
    ∃ R : HandleData.Rounding D.P, ∀ y, y ∈ R.zone ↔ D.e y ∈ S.glue.rounding.zone := by
  let R := S.glue.rounding
  have off (p) : R.left p ∉ range J.i := by
    rintro ⟨x,hx⟩
    exact Set.disjoint_left.mp clean (mem_range_self x)
      ⟨_,(R.oldChart p).symm.trans (congrArg S.glue.old hx.symm)⟩
  obtain ⟨l,hl,el⟩ := liftProduct (q := charts V₁.W.smooth) J.emb R.leftProduct
    (fun p => onRight J _ (off p)) (fun _ _ _ => J.jp _)
  obtain ⟨j,hj,ej⟩ := liftProduct (q := charts D.W.smooth) D.emb R.product
    (fun p => D.covers _ (Set.disjoint_right.mp clean (mem_range_self p)))
    (fun _ _ _ => D.matches clean _)
  refine ⟨{ radius := R.radius, support := R.support, pos := R.pos, small := R.small
            graph := R.graph, smooth := R.smooth, domain := R.domain, shape := R.shape
            change := R.change, fixed := R.fixed, chart := j, product := hj
            left := l, right := R.right, leftProduct := hl, rightProduct := R.rightProduct
            leftFace := fun p => (sameBoundary hl R.leftProduct p).trans (R.leftFace p)
            rightWall := R.rightWall, rightFree := R.rightFree, center := R.center
            oldChart := fun p => D.emb.injective ((D.old _).trans
              ((congrArg S.glue.old (el p)).trans ((R.oldChart p).trans (ej _).symm)))
            blockChart := fun p => D.emb.injective ((D.block _).trans
              ((R.blockChart p).trans (ej _).symm)) },?_⟩
  intro y
  constructor
  · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,(ej p).symm⟩
  · rintro ⟨p,hp,he⟩; exact ⟨p,hp,D.emb.injective ((ej p).trans he)⟩

theorem Piece.signed (clean : Clean J S) (z)
    (hz : S.glue.old ((X.outgoing.map ∘ a₁.a) z) ∉ S.glue.rounding.zone) :
    signedPatch D.P z := by
  have off := Set.disjoint_right.mp (disjointTop J) (mem_range_self (f := X.outgoing.map) (a₁.a z))
  have away : S.glue.old (X.outgoing.map (a₁.a z)) ∉ leftImage J S := by
    rintro ⟨x,hx⟩
    exact off ⟨x,S.glue.oldEmb.injective hx⟩
  let := I₁.compact
  let := X.W.smooth.topologicalManifold.hausdorff
  have cl := (isCompact_range (show Continuous J.i from J.reverse.emb.continuous)).isClosed
  obtain ⟨O,r,op,ho,hr,inner,j,l,g,hj,hl,hg,ll,jj,ctr,sides⟩ :=
    Upper.shrinkSigned S.glue.toPushout z (S.glue.glue z hz)
      (cl.isOpen_compl.mem_nhds off) ((leftClosed J S).isOpen_compl.mem_nhds away)
  obtain ⟨l',hl',el⟩ := liftProduct (q := charts V₁.W.smooth) J.emb hl
    (fun p => onRight J _ (ll p)) (fun _ _ _ => J.jp _)
  obtain ⟨j',hj',ej⟩ := liftProduct (q := charts D.W.smooth) D.emb hj
    (fun p => D.covers _ (jj p)) (fun _ _ _ => D.matches clean _)
  refine ⟨O,r,op,ho,hr,inner,j',l',g,hj',hl',hg,?_,?_⟩
  · intro p hp
    refine ⟨J.emb.injective ((el p).trans ((ctr p hp).1.trans ?_)),(ctr p hp).2⟩
    rw [J.top]; rfl
  · intro p t ht
    have rel := sides p t ht
    exact ⟨D.emb.injective ((ej _).trans (rel.1.trans
      ((congrArg S.glue.old (el p).symm).trans (D.old _).symm))),
      fun s hs => D.emb.injective ((ej _).trans ((rel.2 s hs).trans (D.block _).symm))⟩


theorem Piece.attach (clean : Clean J S) :
    ∃ T : Attachment V₁.W D.W (V₁.outgoing.map ∘ a₁.a), T.toPushout = D.P := by
  obtain ⟨R,zone⟩ := D.round clean
  have foot : framed V₁.W (V₁.outgoing.map ∘ a₁.a) := by
    refine ⟨a₁.dim,?_,(faceEmbedding V₁.outgoing).comp a₁.emb,?_⟩
    · rintro _ ⟨w,rfl⟩; exact (V₁.outgoing.incl _).property
    · intro z n s p t ht
      exact (a₁.smooth _ n s p t ht).trans (facePlots V₁.outgoing _ n s _ t rfl)
  refine ⟨⟨D.P,foot,R,?_,?_,?_⟩,rfl⟩
  · intro x hz ha
    have h : S.glue.old (J.j x) ∉ S.glue.rounding.zone := by
      rw [← D.old,← zone]; exact hz
    have hx : J.j x ∉ range (X.outgoing.map ∘ a₁.a) := by
      rw [J.top,Function.comp_assoc,range_comp,J.emb.injective.mem_set_image]; exact ha
    intro n s p t ht
    have eq := D.matches clean _ n s (D.P.old ∘ p) t (congrArg D.P.old ht)
    rw [← Function.comp_assoc,show D.e ∘ D.P.old = S.glue.old ∘ J.j from funext D.old,
      Function.comp_assoc] at eq
    exact (J.jp _ n s p t ht).trans ((S.glue.original _ h hx _ s _ t (congrArg J.j ht)).trans eq.symm)
  · intro x hz ha
    have h : S.glue.block x ∉ S.glue.rounding.zone := by
      rw [← D.block,← zone]; exact hz
    intro n s p t ht
    have eq := D.matches clean _ n s (D.P.block ∘ p) t (congrArg D.P.block ht)
    rw [← Function.comp_assoc,show D.e ∘ D.P.block = S.glue.block from funext D.block] at eq
    exact (S.glue.added _ h ha _ s _ t ht).trans eq.symm
  · intro z hz
    apply D.signed clean z
    rw [zone,D.old] at hz
    rw [Function.comp_apply,congrFun J.top (a₁.a z)]; exact hz

theorem topOutside (J : Join I₁ V₁ X) (S : Step X.outgoing Z.outgoing a₁) (y) :
    Z.outgoing.map y ∉ leftImage J S := by
  obtain ⟨p,rfl⟩ := S.endMap.quotientMap.surjective y
  cases p with
  | inl z =>
    change Z.outgoing.map (S.endMap.keep z) ∉ _
    rw [S.oldEnd]
    rintro ⟨x,hx⟩
    exact Set.disjoint_left.mp (disjointTop J) (mem_range_self x)
      ⟨z.val,(S.glue.oldEmb.injective hx).symm⟩
  | inr p =>
    change Z.outgoing.map (S.endMap.insert p) ∉ _
    rw [S.newEnd]
    exact Set.disjoint_right.mp (disjointBlock J S) (mem_range_self _)

theorem Piece.inLeft (x) : D.e (D.P.old (V₁.incoming.map x)) ∈ leftImage J S :=
  ⟨I₁.outgoing.map x,(D.meet _ _).mpr ⟨x,rfl,rfl⟩⟩

theorem Piece.inReg (clean : Clean J S) (x) :
    RegularNear V₁.W D.W D.P.old (V₁.incoming.map x) := by
  apply D.localOld
  rw [← D.old]
  exact Set.disjoint_left.mp (cleanOff J S clean) (D.inLeft x)


theorem Piece.mark (clean : Clean J S)
    (base : S.glue.old ∘ X.incoming.map = Z.incoming.map) :
    ∃ (F : Face D.W L) (G : Face D.W N), F.map = D.P.old ∘ V₁.incoming.map ∧
      Z.outgoing.map = D.e ∘ G.map ∧ Disjoint (range F.incl) (range G.incl) ∧
      range F.incl ∪ range G.incl = univ := by
  choose g hg using fun y => D.covers _ (topOutside J S y)
  let f := D.P.old ∘ V₁.incoming.map
  have eg : IsEmbedding g := D.emb.of_comp_iff.mp
    (show IsEmbedding (D.e ∘ g) by rw [show D.e ∘ g = Z.outgoing.map from funext hg]
                                   exact faceEmbedding _)
  have pg : ∀ x, matchesAt (charts N.smooth) (charts D.W.smooth) g x := by
    intro x n s p t ht
    have h := D.matches clean _ n s (g ∘ p) t (congrArg g ht)
    rw [← Function.comp_assoc,show D.e ∘ g = Z.outgoing.map from funext hg] at h
    exact (facePlots Z.outgoing _ n s _ t ht).trans h.symm
  have ef := D.P.oldEmb.comp (faceEmbedding V₁.incoming)
  have pf : ∀ x, matchesAt (charts L.smooth) (charts D.W.smooth) f x := by
    intro x n s p t ht
    exact (facePlots V₁.incoming _ n s _ t ht).trans
      ((mem_of_mem_nhds (D.inReg clean x).2).2 n s _ t (congrArg V₁.incoming.map ht))
  have dis (x y) : f x ≠ g y := by
    intro h
    exact topOutside J S y ((hg y) ▸ (show D.e (g y) ∈ leftImage J S by rw [← h]; exact D.inLeft x))
  have cov : JointTopology.boundary D.W.smooth = range f ∪ range g := by
    ext x
    constructor
    · intro hx
      by_cases hit : D.e x ∈ leftImage J S
      · obtain ⟨t,ht⟩ := hit
        obtain ⟨u,_,hu⟩ := (D.meet _ _).mp ht
        exact .inl ⟨u,hu⟩
      have bd := (regularBoundary (D.localEnd x hit)).mpr hx
      have all : (⟨D.e x,bd⟩ : JointTopology.boundary Z.W.smooth) ∈
          range Z.incoming.incl ∪ range Z.outgoing.incl := Z.cover.symm ▸ mem_univ _
      rcases all with ⟨u,hu⟩|⟨u,hu⟩
      · have eu : Z.incoming.map u = D.e x := congrArg Subtype.val hu
        rw [← base,J.bot] at eu
        exact (hit ⟨I₁.incoming.map u,eu⟩).elim
      · exact .inr ⟨u,D.emb.injective ((hg u).trans (congrArg Subtype.val hu))⟩
    · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
      · exact (regularBoundary (D.inReg clean u)).mpr (V₁.incoming.incl u).property
      · apply (regularBoundary (D.localEnd _ (by rw [hg]; exact topOutside J S u))).mp
        rw [hg]; exact (Z.outgoing.incl u).property
  obtain ⟨T,hT,_⟩ := DCollar.full D.W
  let i : L.X → JointTopology.boundary D.W.smooth := fun x =>
    ⟨f x,cov.symm ▸ Or.inl (mem_range_self x)⟩
  let j : N.X → JointTopology.boundary D.W.smooth := fun x =>
    ⟨g x,cov.symm ▸ Or.inr (mem_range_self x)⟩
  have u := C3_1.boundaryParam (W := D.W) hT
  have fi := boundaryEmbeddingOfPlots (W := D.W) (L := L) hT i ef pf
  have gj := boundaryEmbeddingOfPlots (W := D.W) (L := N) hT j eg pg
  obtain ⟨F,G,hF,hG,s,u⟩ := C3_1.makeEnds (A := L) (B := N) D.W f g
    ((C3_1.paramEmb fi).comp u) ((C3_1.paramEmb gj).comp u) dis cov
  exact ⟨F,G,hF,by rw [hG]; exact (funext hg).symm,s,u⟩

theorem Piece.step (clean : Clean J S) (G : Face D.W N) (out : Z.outgoing.map = D.e ∘ G.map) :
    ∃ T : Step V₁.outgoing G a₁, T.endMap = S.endMap ∧ T.glue.old = D.P.old := by
  obtain ⟨B,hB⟩ := D.attach clean
  have ho : B.old = D.P.old := congrArg Pushout.old hB
  have hb : B.block = D.P.block := congrArg Pushout.block hB
  refine ⟨⟨B,S.endMap,?_,?_⟩,rfl,ho⟩
  · intro x
    apply D.emb.injective
    rw [ho,D.old]
    exact (congrFun out _).symm.trans ((S.oldEnd x).trans (congrArg S.glue.old (congrFun J.top _)))
  · intro x
    apply D.emb.injective
    rw [hb,D.block]
    exact (congrFun out _).symm.trans (S.newEnd x)



theorem Piece.collar (clean : Clean J S) (F : Face D.W L)
    (hf : F.map = D.P.old ∘ V₁.incoming.map) :
    ∃ (c : HandleData.Collar L.smooth D.W F.map) (le : c.width ≤ J.r.width),
      ∀ (x : L.X) (t : Ico (0:ℝ) c.width),
        let s : Ico (0:ℝ) J.r.width := ⟨t.val,t.property.1,t.property.2.trans_le le⟩
        c.j (x,t) = D.P.old (J.r.j (x,s)) ∧
          S.glue.old (J.j (J.r.j (x,s))) ∉ unsafeSet S := by
  let := L.closed.1
  let t : Ico (0:ℝ) J.r.width := ⟨0,le_rfl,J.r.pos⟩
  let O := (S.glue.old ∘ J.j ∘ J.r.j) ⁻¹' (unsafeSet S)ᶜ
  have op : IsOpen O := (unsafeClosed S).isOpen_compl.preimage
    (S.glue.oldEmb.continuous.comp (J.emb.continuous.comp J.r.product.1.continuous))
  have sub : (univ : Set L.X) ×ˢ {t} ⊆ O := by
    rintro ⟨x,u⟩ ⟨_,hu⟩
    obtain rfl : u = t := hu
    change S.glue.old (J.j (J.r.j (x,t))) ∉ unsafeSet S
    rw [show J.r.j (x,t) = _ from J.r.base x,← D.old]
    exact Set.disjoint_left.mp (cleanOff J S clean) (D.inLeft x)
  obtain ⟨U,B,_,ob,hU,hB,cov⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op sub
  obtain ⟨r,hr,hit⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds (hB (mem_singleton t)))
  let w := min r J.r.width
  have hw : 0 < w := lt_min hr J.r.pos
  have le : w ≤ J.r.width := min_le_right _ _
  let inc := fun u : Ico (0:ℝ) w =>
    (⟨u.val,u.property.1,u.property.2.trans_le le⟩ : Ico (0:ℝ) J.r.width)
  let v := Prod.map (id : L.X → L.X) inc
  have safe (p : L.X × Ico (0:ℝ) w) : v p ∈ O := by
    apply cov
    refine ⟨hU (mem_univ _),hit ?_⟩
    change dist p.2.val 0 < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg p.2.property.1]
    exact p.2.property.2.trans_le (min_le_left _ _)
  have hp : openProduct (pair (charts L.smooth) (ambient Subtype.val))
      (charts V₁.W.smooth) (J.r.j ∘ v) :=
    ⟨J.r.product.1.comp (IsOpenEmbedding.id.prodMap (heightInclusion le)),
      fun _ n s p x _ => J.r.product.2 _ n s (v ∘ p) x rfl⟩
  have h := regularProduct (W := V₁.W) (Y := D.W) D.P.oldEmb hp
    (fun p => mem_of_mem_nhds (D.localOld _ (safe p)).2)
  exact ⟨⟨w,hw,_,fun x => (congrArg D.P.old (J.r.base x)).trans (congrFun hf x).symm,
    fun p => (sameBoundary h hp p).trans (J.r.inward (v p)),h⟩,le,
    fun x u => ⟨rfl,safe (x,u)⟩⟩


include D in
theorem Piece.finish (clean : Clean J S)
    (base : S.glue.old ∘ X.incoming.map = Z.incoming.map) :
    ∃ (Y : Cobordism L N) (K : Join I₁ Y Z) (T : Step V₁.outgoing Y.outgoing a₁),
      T.endMap = S.endMap ∧ T.glue.old ∘ V₁.incoming.map = Y.incoming.map ∧
      K.i = S.glue.old ∘ J.i := by
  obtain ⟨F,G,hf,hg,sep,cov⟩ := D.mark clean base
  obtain ⟨T,et,eo⟩ := D.step clean G hg
  obtain ⟨c,le,agree⟩ := D.collar clean F hf
  let Y : Cobordism L N := ⟨D.W,D.cp,F,G,sep,cov⟩
  let i := S.glue.old ∘ J.i
  have ei : IsEmbedding i := S.glue.oldEmb.comp J.reverse.emb
  have safe (x) : i x ∉ unsafeSet S :=
    Set.disjoint_left.mp (cleanOff J S clean) (mem_range_self x)
  have ip : ∀ x, matchesAt (charts I₁.W.smooth) (charts Z.W.smooth) i x := by
    intro x n s p z hz
    exact (J.ip x n s p z hz).trans ((oldRegular S _ (safe x)).2 n s _ z (congrArg J.i hz))
  let inc : Ioo (-J.l.width) c.width → Ioo (-J.l.width) J.r.width :=
    fun u => ⟨u.val,u.property.1,u.property.2.trans_le le⟩
  have oi : IsOpenEmbedding inc := IsOpenEmbedding.id.restrict
    (show MapsTo id (Ioo (-J.l.width) c.width) (Ioo (-J.l.width) J.r.width) from
      Ioo_subset_Ioo le_rfl le) isOpen_Ioo
  let v := Prod.map (id : L.X → L.X) inc
  have prod : openProduct (pair (charts L.smooth) (ambient Subtype.val))
      (charts X.W.smooth) (J.seam ∘ v) :=
    ⟨J.prod.1.comp (IsOpenEmbedding.id.prodMap oi),fun _ n s p z _ =>
      J.prod.2 _ n s (v ∘ p) z rfl⟩
  have good (p : L.X × Ioo (-J.l.width) c.width) :
      (J.seam ∘ v) p ∈ regularPart X.W Z.W S.glue.old := by
    apply oldRegular
    rcases le_total p.2.val 0 with h|h
    · rw [Function.comp_apply,J.neg (v p) h]
      exact safe _
    · rw [Function.comp_apply,J.pos (v p) h]
      exact (agree p.1 ⟨p.2.val,h,p.2.property.2⟩).2
  let K : Join I₁ Y Z := {
    i := i
    j := D.e
    left := DGlue.embeddingOfMatches ei (DGlue.smoothOfMatches ei.continuous ip) ip
    right := DGlue.embeddingOfMatches D.emb (DGlue.smoothOfMatches D.emb.continuous
      (D.matches clean)) (D.matches clean)
    ip := ip
    jp := D.matches clean
    bot := by rw [← base,J.bot]; rfl
    top := hg
    meet := by
      intro x y
      change i x = D.e y ↔ ∃ z, I₁.outgoing.map z = x ∧ F.map z = y
      rw [hf]; exact D.meet x y
    sur := by
      intro z
      by_cases h : z ∈ leftImage J S
      · obtain ⟨x,hx⟩ := h
        exact ⟨.inl x,hx⟩
      obtain ⟨y,hy⟩ := D.covers _ h
      exact ⟨.inr y,hy⟩
    l := J.l
    r := c
    seam := S.glue.old ∘ J.seam ∘ v
    prod := regularProduct S.glue.oldEmb prod good
    neg := fun p h => congrArg S.glue.old (J.neg (v p) h)
    pos := by
      intro p h
      rw [Function.comp_apply,Function.comp_apply,J.pos (v p) h,
        (agree p.1 ⟨p.2.val,h,p.2.property.2⟩).1,D.old]
      rfl }
  exact ⟨Y,K,T,et,by rw [eo]; exact hf.symm,rfl⟩

end Cut

theorem restrictStep : RestrictStep := by
  intro d k q A L M N I V X Z a hd hk hq J S base
  let := I.compact
  have hi : Continuous J.i := J.reverse.emb.continuous
  have miss : Disjoint (range J.i) (range (X.outgoing.map ∘ a.a)) :=
    Disjoint.mono_right (range_comp_subset_range _ _) (disjointTop J)
  obtain ⟨T,eq,bot,off,H,h0,h1⟩ := shrinkTracked (X := X) (Z := Z) hk hq S base
    (isCompact_range hi) miss
  have clean : Clean J T := by
    unfold Clean leftImage
    rw [range_comp]; exact off
  let w : Wall k q := (⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩,⟨0,by simp⟩)
  obtain ⟨D⟩ := buildPiece J T clean w
  obtain ⟨Y,K,R,er,old,ei⟩ := D.finish clean bot
  refine ⟨Y,K,R,er.trans eq,old,⟨fun p => H (J.i (I.outgoing.map p.1),p.2),
    H.continuous.comp ((hi.comp ((faceEmbedding I.outgoing).continuous.comp
      continuous_fst)).prodMk continuous_snd)⟩,fun x => h0 _,?_⟩
  intro x
  rw [ei]
  exact h1 _

end IndexGeometry.TOP08.SlideReversal.GeometryStep

namespace IndexGeometry.TOP08.SlideReversal
open Geometry JointTopology MatrixDualSpec BandSpec PairedLowerLinks.Models
open JointTopology.HandleData JointTopology.SurgeryData
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.Topology

theorem reverseOfOrientation : SlideReversalSpec.statement :=
  GeometryStep.fromRestriction GeometryStep.restrictStep

theorem reverse {d k l n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C k) (hd : 5 ≤ d) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (sum : k+l=d) (side : k=2 ∨ l=2)
    (o : Nonempty (GEO12.Orientation (space T.middle.toBody (by omega))))
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    {p : E → C.W.X} (hp : regularCover p)
    (A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) (inc : incidenceAt T p A) :
    ∃ U : TwoLayer (DualData.turn C) l,
      incidenceAt U p (Matrix.of fun i j => (1 : ℤˣ).val • bar (A j i)) :=
  onModel reverseOfOrientation T hd hk hl sum side o hp A inc

end IndexGeometry.TOP08.SlideReversal
