import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Kernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.Kernel
open SimpleMaps KernelSpec DeckSpec
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {C D K : Chains G}
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open private joinRows joinBasis succAll shiftExists from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

theorem existsFiberProof : ExistsFiber.{u} := by
  intro G _ C D f
  let r := fun i => D.r (i+1) + C.r i
  have hb : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
    obtain ⟨a,b,c⟩ := C.bounded
    obtain ⟨l,h,d⟩ := D.bounded
    refine ⟨min a (l-1),max b h,fun i hi => ?_⟩
    unfold r
    rw [c _ (by omega),d _ (by omega)]
  let e := fun i => joinRows (G := G)
    (finSumFinEquiv : Fin (D.r (i+1)) ⊕ Fin (C.r i) ≃ Fin (r i))
  let d := fun i => (e i).toLinearMap ∘ₗ
    (-coneD (C.d i) (D.d (i+1)) (f.app (i+1))) ∘ₗ (e (i+1)).symm.toLinearMap
  have bd (i : ℤ) y x : d i (e (i+1) (y,x)) =
      e i (-(D.d (i+1) y + f.app (i+1) x),C.d i x) := by
    simp only [d,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    change e i (-(D.d (i+1) y + f.app (i+1) x), - -C.d i x) = _
    rw [neg_neg]
  have dd (i : ℤ) x : d i (d (i+1) x) = 0 := by
    obtain ⟨⟨y,z⟩,rfl⟩ := (e (i+1+1)).surjective x
    rw [bd,bd,map_neg,map_add,D.dd,f.comm,C.dd]
    simp
  exact ⟨⟨r,hb,d,dd⟩,⟨⟨e,fun i => ⟨_,joinBasis _⟩,bd⟩⟩⟩

theorem columnsProof : Columns.{u} := by
  intro G _ n m a x
  constructor
  · intro g j
    exact (DeckChains.conversion.{0,u} (G := G)).2.2.1 g (x j)
  · intro j
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin n → ℤ[G]) := by
      ext1 k
      simp [Finset.sum_apply,Pi.single_apply]
    unfold col
    conv => lhs; rw [hx]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,DeckChains.bar_mul]

open P202.Cellular P202Specs.Topology P202.Topology.MappingCylinder
open GeometryRows CylinderTracks
open private liftMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

theorem liftedProof : Lifted.{u} := by
  intro X Y Z _ _ _ _ _ _ _ _ _ f p b A B hf h
  have hp := ((Covering.cw Z).2.2.2 b).2.1.1
  obtain ⟨ω,_⟩ := DeckChains.coneCoordinates.{u}
  obtain ⟨W,l,⟨P⟩⟩ := frameExists (p.comp f) b A hp ω
  obtain ⟨W',k,⟨Q⟩⟩ := frameExists p b B hp ω
  obtain ⟨U,⟨e⟩⟩ := enumerate P
  obtain ⟨V,⟨d⟩⟩ := enumerate Q
  let F := liftMap P Q f (fun _ => rfl) (fun _ _ hx => Cells.cellular_skeletonLT f hf hx)
  have H : Set.MapsTo F.map P.B.carrier Q.B.carrier := by
    rw [P.carrier,Q.carrier]
    exact fun _ hz => h hz
  obtain ⟨m,hm,_⟩ := DeckChains.Assembly.map_rows P Q f F H (fun _ => rfl)
  obtain ⟨a,ha⟩ := enumerateMap e d m hm.2
  obtain ⟨K,hK⟩ := existsFiberProof a
  exact ⟨U,V,a,K,hK,ω,l,k,W,W',P,Q,e,d,m,hm,ha⟩

theorem sequencesProof : Sequences.{u} := by
  intro G _ A C B U D V L K R S T a f b hi hp l k r
  let e := fun i => ((l.e i).symm.prodCongr (r.e i).symm).trans
    ((LinearEquiv.prodProdProdComm _ _ _ _ _).trans
      (((T.e (i+1)).prodCongr (S.e i)).trans (k.e i)))
  have eq (i : ℤ) u x v y : e i (l.e i (u,x),r.e i (v,y)) =
      k.e i (T.e (i+1) (u,v), S.e i (x,y)) := by simp [e]
  have std (i : ℤ) : Standard (e i) := by
    obtain ⟨p,pu,px⟩ := l.basis i
    obtain ⟨q,qv,qy⟩ := r.basis i
    obtain ⟨t,tu,tv⟩ := T.basis (i+1)
    obtain ⟨s,sx,sy⟩ := S.basis i
    obtain ⟨w,wt,ws⟩ := k.basis i
    let σ := (Equiv.sumCongr p.symm q.symm).trans
      ((Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.sumCongr t s).trans w))
    have lz : l.e i (0,0) = 0 := map_zero _
    have rz : r.e i (0,0) = 0 := map_zero _
    have sz : S.e i (0,0) = 0 := map_zero _
    have tz : T.e (i+1) (0,0) = 0 := map_zero _
    refine ⟨σ,?_,?_⟩
    · intro j
      obtain ⟨j,rfl⟩ := p.surjective j
      rw [← rz]
      cases j with
      | inl j => rw [← pu,eq,tu,sz,wt]; simp [σ]
      | inr j => rw [← px,eq,sx,tz,ws]; simp [σ]
    · intro j
      obtain ⟨j,rfl⟩ := q.surjective j
      rw [← lz]
      cases j with
      | inl j => rw [← qv,eq,tv,sz,wt]; simp [σ]
      | inr j => rw [← qy,eq,sy,tz,ws]; simp [σ]
  refine ⟨⟨e,std,?_,?_⟩,eq⟩
  · intro i z
    obtain ⟨⟨u,x⟩,rfl⟩ := (l.e (i+1)).surjective z
    have rz (i : ℤ) : r.e i (0,0) = 0 := map_zero _
    rw [← rz (i+1),eq,k.bd,T.inc,S.inc,hi,l.bd,← rz i,eq,← map_add,← map_neg]
    simp
  · intro i z w
    obtain ⟨⟨u,x⟩,rfl⟩ := (l.e (i+1)).surjective z
    obtain ⟨⟨v,y⟩,rfl⟩ := (r.e (i+1)).surjective w
    rw [eq,k.bd,r.bd]
    simp only [e,LinearEquiv.symm_trans_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_symm,LinearEquiv.prodCongr_apply,
      LinearEquiv.prodProdProdComm_symm,LinearEquiv.prodProdProdComm_apply,
      LinearEquiv.symm_symm,map_neg,map_add,Prod.fst_neg,Prod.snd_neg,Prod.snd_add,
      T.proj,S.proj,hp]

open BasedComplex
private theorem middleExact {A B : BasedComplex G} {r : ℤ → ℕ}
    (d : ∀ i : ℤ, (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G]))
    (e : ∀ i, (A.V i × B.V i) ≃ₗ[ℤ[G]] (Fin (r i) → ℤ[G]))
    (dd : ∀ i x, d i (d (i+1) x) = 0)
    (ci : ∀ i x, d i (e (i+1) (x,0)) = e i (A.d i x,0))
    (cq : ∀ i x y, ((e i).symm (d i (e (i+1) (x,y)))).2 = B.d i y) :
    ∀ i, LinearMap.ker (d i) = LinearMap.range (d (i+1)) := by
  intro i
  ext z
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · obtain ⟨⟨x,y⟩,rfl⟩ := (e (i+1)).surjective z
    intro hz
    have hy := cq i x y
    rw [hz,map_zero,Prod.snd_zero,eq_comm,← LinearMap.mem_ker,B.exactAt] at hy
    obtain ⟨v,rfl⟩ := hy
    obtain ⟨⟨a,b⟩,hab⟩ := (e (i+1)).surjective (d (i+1) (e (i+1+1) (0,v)))
    have hb := cq (i+1) 0 v
    rw [← hab,LinearEquiv.symm_apply_apply] at hb
    change b = _ at hb
    subst b
    have h : e (i+1) (x - a,0) =
        e (i+1) (x,B.d (i+1) v) - d (i+1) (e (i+1+1) (0,v)) := by
      rw [← hab,← map_sub]; simp
    have hx : A.d i (x-a) = 0 := by
      have hh := ci i (x-a)
      rw [h,map_sub,hz,dd,sub_zero,eq_comm,map_eq_zero_iff _ (e i).injective] at hh
      exact (Prod.mk_eq_zero.mp hh).1
    rw [← LinearMap.mem_ker,A.exactAt] at hx
    obtain ⟨u,hu⟩ := hx
    exact ⟨e _ (u,0) + e _ (0,v),by rw [map_add,ci,hu,h,sub_add_cancel]⟩
  · rintro ⟨x,rfl⟩
    exact dd i x

private theorem idZero (C : Chains G) : torsion (identity C) 0 := by
  have he : Equivalence (identity C) := by
    refine ⟨identity C,⟨fun _ => 0,?_⟩,⟨fun _ => 0,?_⟩⟩ <;> intros <;> simp [comp,identity]
  obtain ⟨t,ht,_⟩ := chainExistenceProof _ he
  have h : t = t+t := torsionUnique ht (chainCompositionProof _ _ _ _ ht ht)
  rwa [show (0 : Wh G) = t by exact add_left_cancel ((add_zero t).trans h)]

private def swapFirst (X Y Z : Type u) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℤ[G] X] [Module ℤ[G] Y] [Module ℤ[G] Z] :
    (X × Y × Z) ≃ₗ[ℤ[G]] (Y × X × Z) where
  toFun t := (t.2.1,t.1,t.2.2)
  invFun t := (t.2.1,t.1,t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def swapIndex (X Y Z : Type) : X ⊕ Y ⊕ Z ≃ Y ⊕ X ⊕ Z where
  toFun
    | .inl x => .inr (.inl x)
    | .inr (.inl y) => .inl y
    | .inr (.inr z) => .inr (.inr z)
  invFun
    | .inl y => .inr (.inl y)
    | .inr (.inl x) => .inl x
    | .inr (.inr z) => .inr (.inr z)
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

open Double
open private addition stdStack inclusion sectionMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

theorem deletionProof : Deletion.{u} := by
  intro G _ C D L K R f hf l S
  obtain ⟨A,a,M,P,ha⟩ := hf
  obtain ⟨B,b,N,Q,hb⟩ := idZero R
  let r := fun i => A.r i + B.r i
  have hr : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
    obtain ⟨u,v,c⟩ := A.bounded
    obtain ⟨s,t,d⟩ := B.bounded
    refine ⟨min u s,max v t,fun i hi => ?_⟩
    unfold r
    rw [c _ (by omega),d _ (by omega)]
  let e := fun i => joinRows (G := G)
    (finSumFinEquiv : Fin (A.r i) ⊕ Fin (B.r i) ≃ Fin (r i))
  let j := fun i => (l.e i).symm.trans (a.e i)
  have jd (i : ℤ) x : A.d (i+1) (j (i+1) x) = -(j i (L.d i x)) := by
    obtain ⟨⟨y,z⟩,rfl⟩ := (l.e (i+1)).surjective x
    simp only [j,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,l.bd,a.boundary]
    rw [← map_neg (a.e i)]
    exact congrArg (a.e i) (Prod.ext (neg_neg _).symm rfl)
  let w := fun i => ((LinearEquiv.refl ℤ[G] (R.V (i+1))).prodCongr (S.e i).symm).trans
    ((swapFirst (G := G) _ _ _).trans (((j i).prodCongr (b.e i)).trans (e (i+1))))
  have ww (i : ℤ) y x z : w i (y,S.e i (x,z)) = e (i+1) (j i x,b.e i (y,z)) := by
    simp [w,swapFirst]
  have wb (i : ℤ) : Standard (w i) := by
    obtain ⟨u,uy,ux⟩ := l.basis i
    obtain ⟨v,vy,vx⟩ := a.basis i
    obtain ⟨s,sl,sr⟩ := S.basis i
    obtain ⟨t,ty,tz⟩ := b.basis i
    have jj (k) : j i (Pi.single k 1) = Pi.single ((u.symm.trans v) k) 1 := by
      obtain ⟨k,rfl⟩ := u.surjective k
      cases k with
      | inl k => rw [← uy]; simp [j,vy]
      | inr k => rw [← ux]; simp [j,vx]
    let σ := (Equiv.sumCongr (Equiv.refl _) s.symm).trans ((swapIndex _ _ _).trans
      ((Equiv.sumCongr (u.symm.trans v) t).trans finSumFinEquiv))
    have sz : S.e i (0,0) = 0 := map_zero _
    have bz : b.e i (0,0) = 0 := map_zero _
    obtain ⟨el,er⟩ := joinBasis (G := G)
      (finSumFinEquiv : Fin (A.r (i+1)) ⊕ Fin (B.r (i+1)) ≃ Fin (r (i+1)))
    refine ⟨σ,?_,?_⟩
    · intro k
      rw [← sz,ww,map_zero,ty]
      exact er _
    · intro k
      obtain ⟨k,rfl⟩ := s.surjective k
      cases k with
      | inl k =>
        rw [← sl,ww,jj,bz]
        simp only [σ,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.symm_apply_apply]
        exact el _
      | inr k =>
        rw [← sr,ww,map_zero,tz]
        simp only [σ,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.symm_apply_apply]
        exact er _
  obtain ⟨d,hd⟩ := shiftExists
    (fun i => (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G]))
    (fun i => (w i).toLinearMap ∘ₗ coneD (K.d i) (R.d (i+1)) (S.quot.app (i+1))
      ∘ₗ (w (i+1)).symm.toLinearMap)
  have db (i : ℤ) y x : d (i+1) (w (i+1) (y,x)) =
      w i (R.d (i+1) y + S.quot.app (i+1) x,-K.d i x) := by
    rw [hd]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    erw [LinearEquiv.symm_apply_apply]
    rfl
  have dd : ∀ i x, d i (d (i+1) x) = 0 := by
    apply succAll
    intro i x
    obtain ⟨⟨y,z⟩,rfl⟩ := (w (i+1+1)).surjective x
    rw [db,db,map_add,R.dd,S.quot.comm,map_neg,map_neg,K.dd]
    simp
    exact map_zero (w i)
  have qs (i : ℤ) x z : S.quot.app i (S.e i (x,z)) = z := by simp [KernelSpec.Seq.quot]
  have ci : ∀ i x, d i (e (i+1) (x,0)) = e i (A.d i x,0) := by
    apply succAll
    intro i x
    obtain ⟨x,rfl⟩ := (j (i+1)).surjective x
    have bz (i : ℤ) : b.e i (0,0) = 0 := map_zero _
    rw [← bz (i+1),← ww,db,qs,S.inc,map_zero,zero_add,← map_neg]
    simp only [Prod.neg_mk,neg_zero,ww,map_neg,bz,jd]
  have cq : ∀ i x y, ((e i).symm (d i (e (i+1) (x,y)))).2 = B.d i y := by
    apply succAll
    intro i x y
    obtain ⟨x,rfl⟩ := (j (i+1)).surjective x
    obtain ⟨⟨y,z⟩,rfl⟩ := (b.e (i+1)).surjective y
    obtain ⟨⟨u,v⟩,h⟩ := (S.e i).surjective (K.d i (S.e (i+1) (x,z)))
    have hv := S.proj i x z
    rw [← h,LinearEquiv.symm_apply_apply] at hv
    change v = _ at hv
    subst v
    rw [← ww,db,qs,← h,← map_neg,b.boundary]
    simp only [Prod.neg_mk,ww,LinearEquiv.symm_apply_apply,identity,LinearMap.id_apply]
  let T := BasedComplex.ofBounded r hr d (middleExact (A := A) (B := B) d e dd ci cq)
  obtain ⟨O⟩ := hasSplit T
  obtain ⟨W⟩ := hasPresentation O
  refine ⟨T,⟨w,wb,db⟩,O,W,?_⟩
  rw [addition (A := A) (B := B) (T := T) e ci cq _ M O N P W Q,ha,hb,add_zero]
  exact stdStack _ _ (fun _ => ⟨_,joinBasis _⟩)

abbrev desuspend (C : Chains G) : Chains G where
  r i := C.r (i+1)
  bounded := by
    obtain ⟨a,b,h⟩ := C.bounded
    exact ⟨a-1,b-1,fun i hi => h _ (by omega)⟩
  d i := -C.d (i+1)
  dd i x := by simp [C.dd]

private theorem prism {E D : Chains G} (h : KernelSpec.Fiber (identity E) D)
    (i : ℤ) (y : E.V (i+1+1+1)) (x : E.V (i+1+1)) :
    -(D.d (i+1) (h.e (i+1+1) (y,x))) =
        h.e (i+1) (-(-(E.d (i+1+1) y) + -x),-E.d (i+1) x) := by
  rw [h.bd,← map_neg,← neg_add]
  rfl

theorem productProof : Product.{u} := by
  intro G _ E D C K h f k
  let g : Map (desuspend E) (desuspend E) :=
    ⟨fun _ => -LinearMap.id,by intros; simp⟩
  have hg : torsion g 0 := by
    apply Transport.monoTorsion g (fun i => Equiv.refl _) (fun i j => (-1,1))
    intro i j
    simp [g,Transport.unit,MonoidAlgebra.single_neg,← MonoidAlgebra.one_def]
  let l : KernelSpec.Fiber g (desuspend D) := {
    e := fun i => h.e (i+1)
    basis := fun i => h.basis (i+1)
    bd := prism h }
  let S : KernelSpec.Seq (desuspend D) K C := {
    e := k.e
    basis := k.basis
    inc := by
      intro i x
      rw [k.bd,map_zero,map_zero,add_zero]
      rfl
    proj := by
      intro i x y
      rw [k.bd,LinearEquiv.symm_apply_apply] }
  exact ⟨S.quot,deletionProof g hg l S,by
    intro i y x
    change ((k.e i).symm (k.e i (y,x))).2 = _
    rw [LinearEquiv.symm_apply_apply]⟩


/-- A partition of the cells of C(X,B) into those in A minus B
and those outside A. The condition is closure under the boundary.
Use B empty for a pair. -/
structure Cut (C : Chains G) where
  a : ℤ → ℕ
  b : ℤ → ℕ
  e : ∀ i, ((Fin (a i) → ℤ[G]) × (Fin (b i) → ℤ[G])) ≃ₗ[ℤ[G]] C.V i
  basis : ∀ i, KernelSpec.Standard (e i)
  closed : ∀ i x, ((e i).symm (C.d i (e (i+1) (x,0)))).2 = 0

namespace Cut
variable (P : Cut C) (Q : Cut D)
def incl (i : ℤ) := (P.e i).toLinearMap ∘ₗ LinearMap.inl _ _ _
def sec (i : ℤ) := (P.e i).toLinearMap ∘ₗ LinearMap.inr _ _ _
def ret (i : ℤ) := LinearMap.fst _ _ _ ∘ₗ (P.e i).symm.toLinearMap
def proj (i : ℤ) := LinearMap.snd _ _ _ ∘ₗ (P.e i).symm.toLinearMap

theorem sum (i : ℤ) x : P.incl i (P.ret i x) + P.sec i (P.proj i x) = x := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (P.e i).surjective x
  simp [incl,ret,sec,proj,← map_add]

theorem restrict_eq (i : ℤ) x : P.incl i (P.ret i (C.d i (P.incl (i+1) x))) =
    C.d i (P.incl (i+1) x) := by
  have h : P.proj i (C.d i (P.incl (i+1) x)) = 0 := P.closed i x
  simpa only [h,map_zero,add_zero] using P.sum i (C.d i (P.incl (i+1) x))

theorem quotient_eq (i : ℤ) x : P.proj i (C.d i (P.sec (i+1) (P.proj (i+1) x))) =
    P.proj i (C.d i x) := by
  have h : P.proj i (C.d i (P.incl (i+1) (P.ret (i+1) x))) = 0 := P.closed i _
  simpa only [map_add,h,zero_add] using
    congrArg (fun z => P.proj i (C.d i z)) (P.sum (i+1) x)

theorem ranks (i : ℤ) : P.a i + P.b i = C.r i := by
  obtain ⟨σ,_⟩ := P.basis i
  simpa using Fintype.card_congr σ

def sub : Chains G where
  r := P.a
  bounded := by
    obtain ⟨u,v,h⟩ := C.bounded
    exact ⟨u,v,fun i hi => by have := P.ranks i; have := h i hi; omega⟩
  d i := P.ret i ∘ₗ C.d i ∘ₗ P.incl (i+1)
  dd i x := by simp only [LinearMap.comp_apply,P.restrict_eq,C.dd,map_zero]

def quotient : Chains G where
  r := P.b
  bounded := by
    obtain ⟨u,v,h⟩ := C.bounded
    exact ⟨u,v,fun i hi => by have := P.ranks i; have := h i hi; omega⟩
  d i := P.proj i ∘ₗ C.d i ∘ₗ P.sec (i+1)
  dd i x := by simp only [LinearMap.comp_apply,P.quotient_eq,C.dd,map_zero]

def sequence : KernelSpec.Seq P.sub C P.quotient where
  e := P.e
  basis := P.basis
  inc i x := (P.restrict_eq i x).symm
  proj i x y := by
    have h := P.quotient_eq i (P.e (i+1) (x,y))
    rw [show P.proj (i+1) (P.e (i+1) (x,y)) = y by simp [proj]] at h
    exact h.symm

variable (f : Map C D) (hf : ∀ i x, Q.proj i (f.app i (P.incl i x)) = 0)
include hf

theorem map_incl (i : ℤ) x : Q.incl i (Q.ret i (f.app i (P.incl i x))) =
    f.app i (P.incl i x) := by
  simpa only [hf,map_zero,add_zero] using Q.sum i (f.app i (P.incl i x))

theorem map_proj (i : ℤ) x : Q.proj i (f.app i (P.sec i (P.proj i x))) =
    Q.proj i (f.app i x) := by
  simpa only [map_add,hf,zero_add] using
    congrArg (fun z => Q.proj i (f.app i z)) (P.sum i x)

def subMap (h : ∀ i x, Q.proj i (f.app i (P.incl i x)) = 0) : Map P.sub Q.sub where
  app i := Q.ret i ∘ₗ f.app i ∘ₗ P.incl i
  comm i x := by
    simp only [sub,LinearMap.comp_apply,map_incl P Q f h,f.comm,P.restrict_eq]

def quotientMap (h : ∀ i x, Q.proj i (f.app i (P.incl i x)) = 0) :
    Map P.quotient Q.quotient where
  app i := Q.proj i ∘ₗ f.app i ∘ₗ P.sec i
  comm i x := by
    simp only [quotient,LinearMap.comp_apply,Q.quotient_eq,f.comm,map_proj P Q f h]

theorem kernels {L R : Chains G} (l : KernelSpec.Fiber (P.subMap Q f hf) L)
    (k : KernelSpec.Fiber f K) (r : KernelSpec.Fiber (P.quotientMap Q f hf) R) :
    ∃ S : KernelSpec.Seq L K R, (torsion (P.subMap Q f hf) 0 → torsion S.quot 0) ∧
      ∀ i u x v y, S.e i (l.e i (u,x),r.e i (v,y)) =
        k.e i (Q.e (i+1) (u,v), P.e i (x,y)) := by
  have hp (i : ℤ) x y : Q.proj i (f.app i (P.e i (x,y))) =
      Q.proj i (f.app i (P.sec i y)) := by
    have h := map_proj P Q f hf i (P.e i (x,y))
    rw [show P.proj i (P.e i (x,y)) = y by simp [proj]] at h
    exact h.symm
  obtain ⟨S,hs⟩ := sequencesProof P.sequence Q.sequence (P.subMap Q f hf) f
    (P.quotientMap Q f hf) (fun i x => (map_incl P Q f hf i x).symm) hp l k r
  exact ⟨S,fun h => deletionProof _ h l S,hs⟩

end Cut

open JointTopology.Homotopy P202.Topology Transport LiftArgument
section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y] [CWStructure Z] [ConnectedSpace Z]
  [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
  (f : ContinuousMap.HomotopyEquiv X Y) (hf : IsCellular f.toFun) (p : C(Y,Z))

set_option maxHeartbeats 4000000 in
/-- The inverse need only be cellular up to homotopy. Use the two composites
over the original and the pulled back cover separately. -/
theorem ambientEquivalence (b : Z) {C D K : Chains (Pi1 Z b)}
    (a : Map C D) (ha : Relative f.toFun p b (emptySubcomplex X) (emptySubcomplex Y) a K)
    (cell : IsCellular f.toFun) : Equivalence a := by
  obtain ⟨_,ω,l,k,W,W',P,Q,e,d,m,⟨⟨F,hF,valF,hm⟩,_⟩,entries⟩ := ha
  have real := realizeEntries e d a m F hF hm entries
  obtain ⟨g,hg,⟨H⟩⟩ := cellularApproximation (emptySubcomplex Y) f.invFun
    (by intro n x hx; simpa using hx.1)
  have hom : f.invFun.Homotopic g := ⟨H.toHomotopy⟩
  have hp := ((Covering.cw Z).2.2.2 b).2.1.1
  let q := (p.comp f.toFun).comp g
  obtain ⟨W₁,r,⟨R⟩⟩ := frameExists q b (emptySubcomplex Y) hp ω
  obtain ⟨W₂,s,⟨S⟩⟩ := frameExists (q.comp f.toFun) b (emptySubcomplex X) hp ω
  obtain ⟨U,⟨j⟩⟩ := enumerate R
  obtain ⟨V,⟨i⟩⟩ := enumerate S
  let back := liftMap R P g (fun _ => rfl) (fun _ _ hx => Cells.cellular_skeletonLT g hg hx)
  let forth := liftMap S R f.toFun (fun _ => rfl)
    (fun _ _ hx => Cells.cellular_skeletonLT f.toFun cell hx)
  have h₁ : Set.MapsTo back.map R.B.carrier P.B.carrier := by
    rw [emptyLift R emptySubcomplex_carrier]
    exact Set.mapsTo_empty _ _
  have h₂ : Set.MapsTo forth.map S.B.carrier R.B.carrier := by
    rw [emptyLift S emptySubcomplex_carrier]
    exact Set.mapsTo_empty _ _
  obtain ⟨u,hu⟩ := realize i j forth h₂ (fun _ _ => rfl)
  obtain ⟨v,hv⟩ := realize j e back h₁ (fun _ _ => rfl)
  apply lastEquiv u v a
  · exact nearId (src := W₂) (g.comp f.toFun) (fun n => (hg n).comp (cell n))
      ((ContinuousMap.Homotopic.comp hom.symm (.refl _)).trans f.left_inv)
      (p.comp f.toFun) emptySubcomplex_carrier hp i e (realizeComp i j e hu hv) (fun _ => rfl)
  · exact nearId (src := W₁) (f.toFun.comp g) (fun n => (cell n).comp (hg n))
      ((ContinuousMap.Homotopic.comp (.refl _) hom.symm).trans f.right_inv)
      p emptySubcomplex_carrier hp j d (realizeComp j e d hv real) (fun z => valF (back.map z))

set_option maxHeartbeats 4000000 in
include hf in
/-- Absolute kernel on a simple boundary component, using the ambient
coefficient ring. No injectivity of the component group is used. -/
theorem simpleBoundary [ConnectedSpace X] [ConnectedSpace Y] (b : Y)
    (ht : SimpleSpec.torsion f.toFun b 0) :
    ∃ (C D K : Chains (Pi1 Z (p b))) (a : Map C D),
      Relative f.toFun p (p b) (emptySubcomplex X) (emptySubcomplex Y) a K ∧ torsion a 0 := by
  have hp := ((Covering.cw Z).2.2.2 (p b)).2.1.1
  obtain ⟨ω,hw⟩ := DeckChains.coneCoordinates.{u}
  obtain ⟨W,l,⟨P⟩⟩ := frameExists (p.comp f.toFun) (p b) (emptySubcomplex X) hp ω
  obtain ⟨W',k,⟨Q⟩⟩ := frameExists p (p b) (emptySubcomplex Y) hp ω
  obtain ⟨C,⟨e⟩⟩ := enumerate P
  obtain ⟨D,⟨d⟩⟩ := enumerate Q
  obtain ⟨cw,_,M,t,r,m,E₀,E,hm,_,_,_,_,h₀,h₁,h₂,d₀,ds⟩ :=
    hw f.toFun hf p (p b) _ _ hp emptySubcomplex_carrier emptySubcomplex_carrier l k P Q
  obtain ⟨a,ha⟩ := enumerateMap e d m hm.2
  obtain ⟨K,hK⟩ := existsFiberProof a
  have H : Relative f.toFun p (p b) (emptySubcomplex X) (emptySubcomplex Y) a K :=
    ⟨hK,ω,l,k,W,W',P,Q,e,d,m,hm,ha⟩
  refine ⟨C,D,K,a,H,?_⟩
  obtain ⟨w,hw,_⟩ := chainExistenceProof a (ambientEquivalence f p (p b) a H hf)
  suffices w = 0 by exact this ▸ hw
  obtain ⟨T,c,L,V,hv⟩ := hw
  let _ := Cells.cwStructure f.toFun hf
  have rt : SimpleSpec.relative (bottomSubcomplex f.toFun hf)
      (p.comp (retract f.toFun)) (p b) w :=
    ⟨T,conePresents e d M m a ha t r E₀ E h₀ h₁ h₂ d₀ ds c,L,V,hv⟩
  obtain ⟨U,J,z,hz⟩ := (cylinderProof f hf b).1
  have h := ((cylinderProof f hf b).2 z hz).2 0
  exact (postRelative (.refl p) (h.1.mpr (h.2.mpr ht)) rt).symm.trans (map_zero _)

end
end IndexGeometry.TOP08.Kernel
