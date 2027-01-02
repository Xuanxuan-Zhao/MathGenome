import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamTopResult
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamVertex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamMiddle
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.SeamTop
open SimpleMaps KernelSpec KernelGeneratorsSpec Preferred SeamTopSpec ConeSwitch
open SeamMiddleAlgebra (project barEval)
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {G : Type} [Group G] {S B R D T C : Chains G} {k m : ℕ}

theorem liftFromSubcomplex (r : Seq S B R) {i : ℤ} (h : ExactAt R i)
    (x : B.V (i+1)) (hx : B.d i x = 0) :
    ∃ a w, S.d i a = 0 ∧ x = r.e (i+1) (a,0) + B.d (i+1) w := by
  obtain ⟨z,hz⟩ := h (r.quot.app (i+1) x) (by rw [r.quot.comm,hx,map_zero])
  let w := r.e (i+1+1) (0,z)
  obtain ⟨⟨a,b⟩,he⟩ := (r.e (i+1)).surjective (x - B.d (i+1) w)
  have hb := congrArg (r.quot.app (i+1)) he
  rw [map_sub,← r.quot.comm] at hb
  simp [Seq.quot,w] at hb
  change b = r.quot.app _ x - R.d _ z at hb
  rw [hz,sub_self] at hb
  subst b
  refine ⟨a,w,?_,(eq_sub_iff_add_eq.mp he).symm⟩
  have ha := congrArg (B.d i) he
  rw [r.inc,map_sub,hx,B.dd,sub_zero] at ha
  exact congrArg Prod.fst ((r.e i).injective (ha.trans (map_zero _).symm))

/-- Each homology class in degree n is represented by the image of a
unique vector in the free stalk. -/
def PresentsHomology (t : Map T B) (n : ℤ) : Prop :=
  (∀ x, out B n x = 0 → ∃ y z, x = t.app n y + B.d n z) ∧
  ∀ y z, t.app n y = B.d n z → y = 0

theorem topOfProduct (c : SeamTopSpec.Product S k m) (hk : 2 ≤ k)
    (n : ℤ) (hn : n = 2*(k : ℤ)) : PresentsHomology c.inTop n := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1,by omega⟩
  obtain ⟨g,⟨h,hh⟩,⟨u,hu⟩⟩ := (torsionExistsIff _).mp ⟨_,c.simple⟩
  constructor
  · intro x hx
    have eq := hu i x
    rw [(out_zero _ _ _).mp hx,map_zero,add_zero] at eq
    obtain ⟨⟨a,b⟩,he⟩ := (c.split.e (i+1)).surjective (g.app (i+1) x)
    rw [c.mid.zero _ (by omega) b] at he
    refine ⟨a,u (i+1) x,?_⟩
    change x = c.map.app _ (c.split.e _ (a,0)) + _
    rw [he]
    exact eq
  · intro y z hy
    let x := c.split.e (i+1) (y,0)
    have eq := hh i x
    change x = g.app _ (c.map.app _ x) + _ + _ at eq
    change c.map.app _ x = _ at hy
    rw [hy,← g.comm,c.zero,c.zero] at eq
    simp only [LinearMap.zero_apply,map_zero,add_zero] at eq
    exact congrArg Prod.fst ((c.split.e (i+1)).injective (eq.trans (map_zero _).symm))

theorem topInclusion (r : Seq S B R) (t : Map T S) (n : ℤ)
    (ht : PresentsHomology t n)
    (hr : Subsingleton (homology R n)) (hr' : Subsingleton (homology R (n+1))) :
    PresentsHomology (comp (inc r) t) n := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1,by omega⟩
  constructor
  · intro x hx
    obtain ⟨a,w,ha,he⟩ := liftFromSubcomplex r ((exactIff _ _).mpr hr) x
      ((out_zero _ _ _).mp hx)
    obtain ⟨y,z,hz⟩ := ht.1 a ((out_zero _ _ _).mpr ha)
    refine ⟨y,r.e (i+1+1) (z,0) + w,?_⟩
    change x = r.e _ (t.app _ y,0) + _
    rw [he,hz,map_add,r.inc,← add_assoc,← map_add]
    simp
  · intro y z hz
    change r.e _ (t.app _ y,0) = _ at hz
    obtain ⟨w,hw⟩ := (exactIff _ _).mpr hr' (r.quot.app (i+1+1) z)
      (by rw [r.quot.comm,← hz]; simp [Seq.quot])
    let v := r.e (i+1+1+1) (0,w)
    obtain ⟨⟨a,b⟩,he⟩ := (r.e (i+1+1)).surjective (z - B.d (i+1+1) v)
    have hb := congrArg (r.quot.app (i+1+1)) he
    rw [map_sub,← r.quot.comm] at hb
    simp [Seq.quot,v] at hb
    change b = r.quot.app _ z - R.d _ w at hb
    rw [hw,sub_self] at hb
    subst b
    have ha := congrArg (B.d (i+1)) he
    rw [r.inc,map_sub,B.dd,sub_zero,← hz] at ha
    exact ht.2 y a (congrArg Prod.fst ((r.e _).injective ha.symm))

/-- Descend the map itself to the two quotients, so the isomorphism
agrees with the marked inclusion on every cycle. -/
theorem topIsoOfPresentation (t : Map T B) (ht : Stalk T (2*k))
    (h : PresentsHomology t (2*k)) : TopIso t k := by
  unfold TopIso
  obtain ⟨i,hi⟩ : ∃ i : ℤ, 2*(k : ℤ) = i+1 := ⟨2*k-1,by omega⟩
  rw [hi] at h ⊢
  let P := LinearMap.range (intoCycles T (i+1))
  let Q := LinearMap.range (intoCycles B (i+1))
  let f : cycles T (i+1) →ₗ[ℤ[G]] cycles B (i+1) :=
    (t.app _ ∘ₗ (cycles T (i+1)).subtype).codRestrict _ (by
      intro x
      apply (out_zero _ i _).mpr
      change B.d i (t.app _ x.val) = 0
      rw [t.comm,ht.diff,map_zero])
  have sends : P ≤ Q.comap f := by
    rintro _ ⟨w,rfl⟩
    exact ⟨t.app _ w,Subtype.ext (t.comm _ w)⟩
  let F := P.mapQ Q f sends
  have bij : Function.Bijective F := by
    constructor
    · apply (injective_iff_map_eq_zero F).mpr
      intro x
      obtain ⟨y,rfl⟩ := P.mkQ_surjective x
      intro hy
      obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero Q).mp
        (show (Submodule.Quotient.mk (f y) : homology B (i+1)) = 0 from hy)
      have yz : y = 0 := Subtype.ext (h.2 y.val w (congrArg Subtype.val hw.symm))
      rw [yz,map_zero]
    · intro x
      obtain ⟨y,rfl⟩ := Q.mkQ_surjective x
      obtain ⟨u,w,hw⟩ := h.1 y.val y.property
      let z : cycles T (i+1) := ⟨u,(out_zero T i u).mpr (ht.diff i u)⟩
      refine ⟨P.mkQ z,Eq.symm ?_⟩
      apply (Submodule.Quotient.eq Q).mpr
      refine ⟨w,Subtype.ext ?_⟩
      change B.d _ w = y.val - t.app _ u
      rw [hw,add_sub_cancel_left]
  exact ⟨LinearEquiv.ofBijective F bij,fun x => ⟨f x,rfl,rfl⟩⟩

theorem topIso (hk : 2 ≤ k) (r : Seq S B R) (q : Map R D) (hq : torsion q 0)
    (hd : Concentrated D ((k : ℤ)+1)) (c : SeamTopSpec.Product S k m) :
    TopIso (comp (inc r) c.inTop) k := by
  apply topIsoOfPresentation _ c.top
  have van (n : ℤ) (hn : n ≠ (k : ℤ)+1) : Subsingleton (homology R n) := by
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1,by omega⟩
    exact TubeLocalKernels.pullVanish q hq _ ((exactIff _ _).mp (hd.1 i hn))
  exact topInclusion r _ _ (topOfProduct c hk _ (by omega))
    (van _ (by omega)) (van _ (by omega))

open private shiftExists from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

def negative (f : Map S B) : Map S B :=
  ⟨fun i => -f.app i,by intro i x; simp [f.comm]⟩

lemma vertexDiff (a : Switch T B D k) (i : ℤ) x : a.F.d i x = 0 := by
  have e := a.split.proj i 0 x
  rw [a.bd,LinearEquiv.symm_apply_apply] at e
  exact e.symm

def reversed (a : Switch T B D k) : Seq a.F a.W D where
  e i := (LinearEquiv.prodComm _ _ _).trans (a.split.e i)
  basis i := by
    obtain ⟨σ,h,g⟩ := a.split.basis i
    exact ⟨(Equiv.sumComm _ _).trans σ,g,h⟩
  inc i x := by
    change a.W.d i (a.split.e (i+1) (0,x)) = a.split.e i (0,a.F.d i x)
    rw [a.bd,map_zero,vertexDiff a]
  proj i x y := by
    change ((a.split.e i).symm (a.W.d i (a.split.e (i+1) (y,x)))).1 = _
    rw [a.bd,LinearEquiv.symm_apply_apply]

lemma map_ext {f g : Map S B} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f; cases g
  congr
  exact funext h

theorem adjust (a : Switch T B D k) (l : Map a.E a.F) (hl : Homotopic a.lastMap l) :
    ∃ t : Map a.E a.W, torsion t 0 ∧ comp (negative a.split.quot) t = negative l ∧
      ∀ i x, (reversed a).quot.app i (t.app i x) = (project a).app i x := by
  let t : Map a.E a.W := {
    app := fun i => (a.split.e i).toLinearMap ∘ₗ (((project a).app i).prod (l.app i))
    comm := by
      intro i x
      change a.W.d i (a.split.e (i+1) _) = a.split.e i _
      simp only [LinearMap.prod_apply,Function.prod,a.bd,(project a).comm,← l.comm,vertexDiff a] }
  have he i x : t.app i x = a.split.e i ((project a).app i x,l.app i x) := rfl
  refine ⟨t,?_,?_,?_⟩
  · apply (chainHomotopyProof a.toSplit t _ 0).mp a.simple
    obtain ⟨h,hh⟩ := hl
    refine ⟨fun i => (a.split.e (i+1)).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ h i,?_⟩
    intro i x
    rw [he,hh,vertexDiff a,add_zero]
    obtain ⟨⟨y,z⟩,e⟩ := (a.split.e (i+1)).surjective (a.toSplit.app (i+1) x)
    simp [project,Switch.lastMap,comp,Seq.quot,← e,a.bd,
      show a.split.e (i+1) (0,0) = 0 from map_zero _,← map_add]
  · apply map_ext
    intro i
    apply LinearMap.ext
    intro x
    simp [comp,negative,he,Seq.quot]
  · intro i x
    simp [reversed,Seq.quot,he]

theorem cancelVertex (a : Switch T B D k) (l : Map a.E a.F) (hl : Homotopic a.lastMap l)
    (f : Fiber (negative l) R) :
    ∃ r : Map R a.E, torsion (comp (project a) r) 0 ∧ ∀ i y x, r.app i (f.e i (y,x)) = x := by
  let r : Map R a.E := {
    app := fun i => LinearMap.snd _ _ _ ∘ₗ (f.e i).symm.toLinearMap
    comm := by
      intro i x
      obtain ⟨⟨y,z⟩,rfl⟩ := (f.e (i+1)).surjective x
      simp [f.bd] }
  have hr i y x : r.app i (f.e i (y,x)) = x := by simp [r]
  refine ⟨r,?_,hr⟩
  obtain ⟨t,ht,eq,pr⟩ := adjust a l hl
  let p := negative a.split.quot
  obtain ⟨K,⟨b⟩⟩ := Kernel.existsFiberProof p
  have hneg : torsion (negative (identity a.F)) 0 := by
    apply KernelDuality.signed_simple
    intro i
    refine ⟨Equiv.refl _,fun _ => 1,?_⟩
    apply LinearMap.ext
    intro x
    funext j
    simpa [SmoothPD.Adjoint.sign,negative,identity] using
      (KernelDuality.signed_app (G := G) (Equiv.refl _) (fun _ => 1) x j).symm
  obtain ⟨q,hq,hqe⟩ := TubeLocalKernels.cancel (reversed a) p _ hneg (by
    intro i x
    change -((a.split.e i).symm (a.split.e i (0,x))).2 = -x
    rw [LinearEquiv.symm_apply_apply]) b
  have eq' : comp p t = negative l := eq
  let f' : Fiber (comp p t) R := ⟨f.e,f.basis,by rw [eq']; exact f.bd⟩
  have hf := KernelDuality.forward_simple t p b f' ht
  apply (chainHomotopyProof _ _ _ 0).mp (by simpa using chainCompositionProof _ _ _ _ hf hq :
    torsion (comp q (KernelDuality.forward t p b f')) 0)
  refine ⟨fun _ => 0,?_⟩
  intro i z
  obtain ⟨⟨y,x⟩,rfl⟩ := (f.e (i+1)).surjective z
  simp only [comp,LinearMap.comp_apply,hr,LinearMap.zero_apply,map_zero,add_zero]
  change _ = q.app _ ((KernelDuality.forward t p b f').app _ (f'.e _ (y,x)))
  rw [KernelDuality.forward_eq,hqe,pr]

open KernelDualitySpec (CoFiber)

/-- With the unsigned dual differential, the dual of the cone of u
is the fibre of the negative transpose. -/
theorem pairedCone (a : Switch T B D k) (u : Map T B) (l : Map a.E a.F)
    (hl : ∀ i j (h : i+j=2*(k : ℤ)+1) x y,
      evalAt (a.vertices.index i j h) x (l.app j y) =
        evalAt (a.dual.index i j h) (u.app i x) y)
    (c : CoFiber (negative u) C) (f : Fiber (negative l) R) :
    ∃ p : Dual (2*(k : ℤ)+1) C R, ∀ i j (h : i+1+j=2*(k : ℤ)+1) x y z w,
      evalAt (p.index (i+1) j h) (c.e i (x,y)) (f.e j (z,w)) =
      evalAt (a.dual.index (i+1) j h) x w +
      evalAt (a.vertices.index i (j+1) (by omega)) y z := by
  let n := 2*(k : ℤ)+1
  have rows (i j : ℤ) (h : i+1+j=n) :
      ∃ σ : Fin (C.r (i+1)) ≃ Fin (R.r j), ∀ x y z w,
        evalAt σ (c.e i (x,y)) (f.e j (z,w)) =
        evalAt (a.dual.index (i+1) j h) x w +
        evalAt (a.vertices.index i (j+1) (by dsimp [n] at h; omega)) y z := by
    obtain ⟨α,hα⟩ := KernelDuality.coord_std _ (c.basis i)
    obtain ⟨β,hβ⟩ := KernelDuality.coord_std _ (f.basis j)
    let v := a.dual.index (i+1) j h
    let t := a.vertices.index i (j+1) (by dsimp [n] at h; omega)
    refine ⟨α.symm.trans ((Equiv.sumCongr v t).trans ((Equiv.sumComm _ _).trans β)),?_⟩
    intro x y z w
    unfold evalAt
    rw [← Equiv.sum_comp α,Fintype.sum_sum_type]
    simp [(hα x y).1,(hα x y).2,(hβ z w).1,(hβ z w).2,v,t]
  choose σ hσ using rows
  obtain ⟨idx,hi⟩ := shiftExists (fun i => ∀ j, i+j=n → Fin (C.r i) ≃ Fin (R.r j)) σ
  have ev (i j : ℤ) (h : i+1+j=n) x y z w :
      evalAt (idx (i+1) j h) (c.e i (x,y)) (f.e j (z,w)) =
      evalAt (a.dual.index (i+1) j h) x w +
      evalAt (a.vertices.index i (j+1) (by dsimp [n] at h; omega)) y z := by
    rw [hi]; exact hσ i j h x y z w
  refine ⟨⟨idx,?_⟩,ev⟩
  intro i j h x y
  obtain ⟨i,rfl⟩ : ∃ i' : ℤ, i = i'+1 := ⟨i-1,by omega⟩
  obtain ⟨⟨b,t⟩,rfl⟩ := (c.e (i+1)).surjective x
  obtain ⟨⟨z,w⟩,rfl⟩ := (f.e (j+1)).surjective y
  rw [c.bd,f.bd,ev,ev]
  have addL {m r : ℕ} (e : Fin m ≃ Fin r) (x y : Fin m → ℤ[G]) z :
      evalAt e (x+y) z = evalAt e x z + evalAt e y z := by
    simp [evalAt,add_mul,Finset.sum_add_distrib]
  have subR {m r : ℕ} (e : Fin m ≃ Fin r) (x : Fin m → ℤ[G]) y z :
      evalAt e x (y-z) = evalAt e x y - evalAt e x z := by
    simp [evalAt,mul_sub,Finset.sum_sub_distrib]
  have negL {m r : ℕ} (e : Fin m ≃ Fin r) (x : Fin m → ℤ[G]) z :
      evalAt e (-x) z = -evalAt e x z := by simp [evalAt,Finset.sum_neg_distrib]
  simp only [negative,LinearMap.neg_apply,sub_neg_eq_add,← sub_eq_add_neg,neg_sub,
    addL,subR,negL]
  rw [a.dual.adj (i+1) j (by omega),a.vertices.adj i (j+1) (by omega),hl]
  abel

/-- On the fibre the first coordinate contracts the transpose. Subtract
that contraction from the specified homotopy of the last map. Pair it
with the inverse homotopy on D to compare the two maps into the split
complex. -/
theorem compareInclusion (a : Switch T B D k) (l : Map a.E a.F)
    (hl : Homotopic a.lastMap l) (f : Fiber (negative l) R)
    (r : Map R a.E) (pr : ∀ i y x, r.app i (f.e i (y,x)) = x)
    (g : Map D R) (hg : Homotopic (comp (comp (project a) r) g) (identity D)) :
    Homotopic (comp a.toSplit (comp r g)) (inc a.split) := by
  obtain ⟨H,hH⟩ := hg
  obtain ⟨s,hs⟩ := hl
  let b (i : ℤ) := LinearMap.fst _ _ _ ∘ₗ (f.e i).symm.toLinearMap
  have contract (i : ℤ) (z : R.V (i+1)) :
      b i (R.d i z) = l.app (i+1) (r.app (i+1) z) := by
    obtain ⟨⟨y,x⟩,rfl⟩ := (f.e (i+1)).surjective z
    simp [b,f.bd,pr,negative,vertexDiff a]
  let K (i : ℤ) := (s i ∘ₗ r.app i - b i) ∘ₗ g.app i
  have vertex (i : ℤ) (x : D.V (i+1)) :
      a.lastMap.app (i+1) (r.app (i+1) (g.app (i+1) x)) + K i (D.d i x) = 0 := by
    simp only [K,LinearMap.comp_apply,LinearMap.sub_apply,← g.comm,contract,← r.comm,
      hs,vertexDiff a,add_zero]
    abel
  refine ⟨fun i => (a.split.e (i+1)).toLinearMap ∘ₗ ((H i).prod (K i)),?_⟩
  intro i x
  change a.split.e (i+1) (x,0) = a.toSplit.app (i+1) (r.app (i+1) (g.app (i+1) x)) +
    a.W.d (i+1) (a.split.e (i+1+1) (H (i+1) x,K (i+1) x)) +
    a.split.e (i+1) (H i (D.d i x),K i (D.d i x))
  apply (a.split.e (i+1)).symm.injective
  rw [a.bd,map_add,map_add,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  apply Prod.ext
  · exact hH i x
  · change 0 = a.lastMap.app _ (r.app _ (g.app _ x)) + 0 + K i (D.d i x)
    rw [add_zero,vertex]

/-- Delete the top stalk by a based cone. Its dual is simple over D,
and restriction to B gives the original inclusion up to homotopy. -/
theorem deletion (hk : 2 ≤ k) (ht : Stalk T (2*k))
    (hb : Below B k) (hd : Below D ((k : ℤ)+1))
    (a : Switch T B D k) (u : Map T B) (hu : a.adjoint u) : Deleted u a := by
  obtain ⟨l,h,h'⟩ := hu
  obtain ⟨C,⟨c⟩⟩ := KernelDuality.cofiber_exists (negative u)
  obtain ⟨R,⟨f⟩⟩ := Kernel.existsFiberProof (negative l)
  obtain ⟨r,hr,pr⟩ := cancelVertex a l h f
  obtain ⟨p,eval⟩ := pairedCone a u l (by
    intro i j e x y
    apply Quadratic.bar.injective
    rw [barEval,barEval]
    exact h' i j e x y) c f
  have eqv := (torsionExistsIff _).mp ⟨_,hr⟩
  obtain ⟨g,hg,hg'⟩ := eqv
  let t : TopCone u C := ⟨c.e,c.basis,by intro i x y; simp [c.bd,negative]⟩
  refine ⟨C,R,t,p,g,r,?_,?_,⟨_,hg',hg⟩,chainInverseProof _ _ hg hg' hr,
    compareInclusion a l h f r pr g hg'⟩
  · intro i j e x y
    obtain ⟨⟨z,w⟩,rfl⟩ := (f.e j).surjective y
    dsimp only [t]
    rw [← barEval,← barEval,eval,pr]
    simp [evalAt]
  · have low : Below C k := by
      intro i hi x hx
      obtain ⟨⟨b,t⟩,rfl⟩ := (c.e i).surjective x
      rw [ht.zero i (by omega) t] at hx ⊢
      have cycle : B.d i b = 0 := by
        obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
        rw [c.bd,map_zero,map_zero,neg_zero,sub_zero] at hx
        exact congrArg Prod.fst ((c.e j).injective (hx.trans (map_zero _).symm))
      obtain ⟨w,hw⟩ := hb i hi b cycle
      exact ⟨c.e (i+1) (w,0),by simp [c.bd,hw]⟩
    have p' : Dual (((k : ℤ)+1)+k) C R := by
      rw [show ((k : ℤ)+1)+k = 2*k+1 by omega]
      exact p
    have conc := (concentration p' _ ⟨g,hg,hg'⟩ hd low).2
    intro i hi
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
    exact (exactIff _ _).mp (conc.1 j hi)

/-- The marked split comparison also yields the unmarked triangle.
Its truncation gives the two vanishing degrees needed for the top map. -/
theorem finishComparison (hk : 2 ≤ k) (r : Seq S B R) (q : Map R D) (hq : torsion q 0)
    (hd : ∀ i : ℤ, i ≤ k → Subsingleton (homology D i))
    (hb : ∀ i : ℤ, i < k → Subsingleton (homology B i))
    (c : SeamTopSpec.Product S k m) (a : Switch c.T B D k)
    (ha : a.adjoint (comp (inc r) c.inTop)) :
    TopIso (comp (inc r) c.inTop) k ∧ Deleted (comp (inc r) c.inTop) a ∧
      Groups B D k m := by
  obtain ⟨g,hg,hg'⟩ := a.equiv
  have stalk : Stalk a.F 1 := by
    intro i hi
    let e := a.vertices.index (2*(k : ℤ)+1-i) i (by omega)
    exact (Fin.equiv_iff_eq.mp ⟨e.symm⟩).trans (c.top _ (by omega))
  have rank : a.F.r 1 = m := by
    let e := c.topIndex.trans (a.vertices.index (2*k) 1 (by omega))
    exact (Fin.equiv_iff_eq.mp ⟨e⟩).symm
  have tri : Triangle B D k m :=
    ⟨a.F,a.W,a.E,a.split,a.dual,g,stalk,rank,a.bd,
      chainInverseProof _ _ hg hg' a.simple⟩
  have groups := truncationProof (by omega : (2 : ℤ) ≤ k) hb hd tri
  exact ⟨topIso hk r q hq groups.1 c,
    deletion hk c.top (fun i hi => (exactIff _ _).mpr (hb _ hi))
      (fun i hi => (exactIff _ _).mpr (hd _ (by omega))) a _ ha,groups⟩

/-- TOP-08, 4.A17. Use the final oriented seam coordinates for the
top inclusion, the deletion and the single-sign middle pairing. -/
theorem statement : SeamTopResultSpec.statement := by
  intro Y ty cy conn fin X ξ k m hk hm A Q z hz sep sk P a v iv hq hi g h hg deg J ht hbd T
  let := T.cw
  intro fm U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD cq cl
    r j hr hj sj hd hb
  obtain ⟨c,idx,geo⟩ := SeamProduct.seamProduct hk hm A Q z hz sep sk P a v iv hq hi g h hg
    deg J ht hbd T fm U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD cq cl
    r j hr hj sj hd hb
  obtain ⟨sw,cap,adj⟩ := SeamVertex.proof hk hm A Q z hz sep sk P a v iv hq hi g h hg
    deg J ht hbd T fm U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD cq cl
    r j hr hj sj hd hb c idx geo
  obtain ⟨c',idx',sw',geo',cap',adj',mid⟩ := SeamMiddle.statement hk hm A Q z hz sep sk
    P a v iv hq hi g h hg deg J ht hbd T fm U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l
    hS hB hR hL hD cq cl r j hr hj sj hd hb c idx sw geo cap adj
  exact ⟨c',idx',sw',geo',cap',adj',mid,finishComparison hk r j.quot sj hd hb c' sw' adj'⟩

end IndexGeometry.TOP08.SeamTop
