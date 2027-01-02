import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamVertexResult
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamComparisons
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamBoundaryClasses
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamCapDefect
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamCapNaturality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.SeamVertex
open SeamTopSpec hiding ev sign
open SimpleMaps KernelSpec Preferred KernelGeneratorsSpec TubeSpec
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {G : Type} [Group G] {T B D E F : Chains G} {k m : ℕ}

open KernelDuality (ev)

/-- Pass from the conjugate pairing in the preferred dual to the left row
evaluation used for the lifted cap. -/
theorem barEvaluation {m n : ℕ} (e : Fin m ≃ Fin n)
    (x : Fin m → ℤ[G]) (y : Fin n → ℤ[G]) :
    Quadratic.bar (evalAt e x y) = ev e y x := by
  simp only [evalAt,ev,map_sum,Quadratic.bar_mul,Quadratic.bar_bar]
  rfl

theorem transposeExists {n : ℤ} (p : Dual n T F) (q : Dual n B E) (u : Map T B) :
    ∃ l : Map E F, ∀ i j (h : i+j=n) x y,
      evalAt (p.index i j h) x (l.app j y) =
      evalAt (q.index i j h) (u.app i x) y := by
  let f := fun j => adjoint (p.index (n-j) j (by omega)) (q.index (n-j) j (by omega))
    (u.app (n-j))
  have ev (i j : ℤ) (h : i+j=n) x y :
      evalAt (p.index i j h) x (f j y) = evalAt (q.index i j h) (u.app i x) y := by
    obtain rfl : i = n-j := by omega
    exact adjoint_eval _ _ _ _ _
  refine ⟨⟨f,?_⟩,ev⟩
  intro j y
  let i := n-j-1
  apply eval_ext (p.index (i+1) j (by omega))
  intro x
  rw [← p.adj i j (by omega),ev,ev,← u.comm,q.adj i j (by omega)]

theorem splitZero (a : Switch T B D k) (hF : Stalk a.F 1)
    (hd : ∀ i : ℤ, i ≤ k → Subsingleton (homology D i)) :
    ∃ t : a.E.V 0 →ₗ[ℤ[G]] a.E.V (0+1), ∀ x, a.E.d 0 (t (a.E.d 0 x)) = a.E.d 0 x := by
  have low : Below a.W 1 := by
    intro i hi x hx
    obtain ⟨⟨z,w⟩,rfl⟩ := (a.split.e (i+1)).surjective x
    rw [a.bd, ← (a.split.e i).map_zero] at hx
    have dz : D.d i z = 0 := congrArg Prod.fst ((a.split.e i).injective hx)
    obtain ⟨y,hy⟩ := (ConeSwitch.exactIff D i).mpr (hd _ (by omega)) z dz
    exact ⟨a.split.e _ (y,0),by rw [a.bd,hy,hF.zero _ (by omega) w]⟩
  obtain ⟨g,h,_⟩ := (torsionExistsIff _).mp ⟨_,a.simple⟩
  have aux (i : ℤ) (hi : i+1 < 1) :
      ∃ t : a.E.V (i+1) →ₗ[ℤ[G]] a.E.V (i+1+1),
        ∀ x, a.E.d (i+1) (t (a.E.d (i+1) x)) = a.E.d (i+1) x := by
    obtain ⟨s,t,ht⟩ := transfer a.toSplit g h (bottom low i hi)
    exact ⟨t,fun x => by simpa only [a.E.dd,map_zero,add_zero] using ht (a.E.d (i+1) x)⟩
  have h0 := aux (-1) (by omega)
  rw [show (-1:ℤ)+1=0 by decide] at h0
  exact h0

theorem homotopyAtOne (hf : Stalk F 1) (f g : Map E F)
    (t : E.V 0 →ₗ[ℤ[G]] E.V (0+1)) (ht : ∀ x, E.d 0 (t (E.d 0 x)) = E.d 0 x)
    (h : ∀ y, E.d 0 y = 0 → f.app (0+1) y = g.app (0+1) y) : Homotopic f g := by
  let s : ∀ i, E.V i →ₗ[ℤ[G]] F.V (i+1) := fun i =>
    if e : i = 0 then e.symm ▸ (show E.V 0 →ₗ[ℤ[G]] F.V (0+1) from
      (g.app (0+1) - f.app (0+1)) ∘ₗ t) else 0
  refine ⟨s,fun i x => ?_⟩
  by_cases hi : i = 0
  · subst i
    have eq := h (x - t (E.d 0 x)) (by rw [map_sub,ht,sub_self])
    rw [map_sub,map_sub] at eq
    rw [hf.zero (0+1+1) (by decide) (s (0+1) x),map_zero,add_zero]
    simp only [s,dite_eq_left,LinearMap.comp_apply,LinearMap.sub_apply]
    rw [← sub_add_cancel (g.app (0+1) x) (g.app (0+1) (t (E.d 0 x))),← eq]
    abel
  · exact (hf.zero _ (by omega) _).trans (hf.zero _ (by omega) _).symm

/-- The test is on cycles in the entire dual. No support condition on y. -/
theorem adjointOfCycles (a : Switch T B D k) (hF : Stalk a.F 1) (u : Map T B)
    (hd : ∀ i : ℤ, i ≤ k → Subsingleton (homology D i))
    (test : ∀ y, a.E.d 0 y = 0 → ∀ t,
      Quadratic.bar (a.lastMap.app (0+1) y (a.vertices.index (2*k : ℕ) (0+1) (by omega) t)) =
      evalAt (a.dual.index (2*k : ℕ) (0+1) (by omega))
        (u.app (2*k : ℕ) (Pi.single t 1)) y) :
    a.adjoint u := by
  obtain ⟨l,hl⟩ := transposeExists a.vertices a.dual u
  obtain ⟨s,hs⟩ := splitZero a hF hd
  refine ⟨l,homotopyAtOne hF _ _ s hs ?_,?_⟩
  case refine_2 =>
    intro i j e x y
    exact (barEvaluation _ _ _).symm.trans
      ((congrArg Quadratic.bar (hl i j e x y)).trans (barEvaluation _ _ _))
  intro y hy
  funext j
  obtain ⟨t,rfl⟩ := (a.vertices.index (2*k : ℕ) (0+1) (by omega)).surjective j
  apply Quadratic.bar.injective
  rw [test y hy,← hl]
  simp [evalAt,Pi.single_apply]

section Fibre
variable {s B R L D : Arrow G} {V : Chains G}

theorem fundamentalImage (q : Diagram s B R) (r : Seq s.ker B.ker R.ker)
    (hr : Induced q r) (c : Product s.ker k m) (i : Fin m)
    (t : s.src.V (2*k : ℕ)) (ht : c.fund i = s.model.e (2*k : ℕ) (0,t)) :
    (comp (inc r) c.inTop).app (2*k : ℕ) (Pi.single (c.topIndex i) 1) =
      B.model.e (2*k : ℕ) (0,q.src.e (2*k : ℕ) (t,0)) := by
  change r.e _ (c.fund i,0) = _
  rw [ht]
  have e := hr (2*k : ℕ) 0 t 0 0
  simp only [Prod.mk_zero_zero,map_zero] at e
  exact e

end Fibre

open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical

open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open KTheoryFoundations.RelativeObstructionStages
open DualCells KernelDualitySpec

open private shiftExists succAll from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
section Residual
variable {A C R J L : Chains G}

/-- Before splitting off the vertices, the correction takes values in
the suspended fibre of the target quotient composed with target cap. -/
theorem vertexCorrection (g : Map C R) (h : Map A C) (q : Map A R)
    (j : Fiber q (Kernel.desuspend J)) (l : CoFiber h L)
    (H : ∀ i, A.V i →ₗ[ℤ[G]] R.V (i+1))
    (hh : ∀ i a, q.app (i+1) a = g.app (i+1) (h.app (i+1) a) +
      R.d (i+1) (H (i+1) a) + H i (A.d i a)) :
    ∃ p : Map L J, ∀ i x a,
      p.app (i+1) (l.e i (x,a)) = j.e i (-(g.app (i+1) x + H i a),a) := by
  obtain ⟨p,hp⟩ := shiftExists (fun i => L.V i →ₗ[ℤ[G]] J.V i)
    (fun i => (j.e i).toLinearMap ∘ₗ
      ((-(g.app (i+1) ∘ₗ LinearMap.fst _ _ _ + H i ∘ₗ LinearMap.snd _ _ _)).prod
        (LinearMap.snd _ _ _)) ∘ₗ (l.e i).symm.toLinearMap)
  have e (i : ℤ) x a :
      p (i+1) (l.e i (x,a)) = j.e i (-(g.app (i+1) x + H i a),a) := by
    rw [hp]
    simp
  refine ⟨⟨p,?_⟩,e⟩
  apply succAll
  intro i z
  obtain ⟨⟨x,a⟩,rfl⟩ := (l.e (i+1)).surjective z
  rw [e,l.bd,e]
  have bd := j.bd i (-(g.app (i+1+1) x + H (i+1) a)) a
  change -J.d (i+1) _ = _ at bd
  rw [neg_eq_iff_eq_neg.mp bd,← map_neg,Prod.neg_mk,neg_neg,hh,map_neg,map_add,
    g.comm,map_sub,map_neg]
  congr 2
  abel

/-- Read a vertex cycle relative to the old boundary. The target term b
is retained when subtracting the boundary of the lift z. -/
theorem readCorrection {Q : Chains G} (s : Seq Q A R)
    (j : Fiber s.quot (Kernel.desuspend J)) (i : ℤ) (b : A.V i) (z : A.V (i+1))
    (hz : R.d i (s.quot.app (i+1) z) = s.quot.app i b) :
    let w := ((s.e i).symm (b - A.d i z)).1
    j.e i (-s.quot.app (i+1) z,b) =
      j.e i (0,s.e i (w,0)) + J.d (i+1) (j.e (i+1) (0,-z)) := by
  intro w
  have eq : s.e i (w,0) = b - A.d i z := by
    apply (s.e i).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Prod.ext
    · rfl
    · change 0 = s.quot.app i (b - A.d i z)
      rw [map_sub,← s.quot.comm,hz,sub_self]
  have bd := j.bd i 0 (-z)
  change -J.d (i+1) _ = _ at bd
  rw [neg_eq_iff_eq_neg.mp bd,eq,← map_neg (j.e i),← map_add]
  simp [Prod.mk_add_mk,Prod.neg_mk]

/-- A strict lift through the switch projection. The vertex projection is
the correction on arbitrary cochains, including the target coordinate. -/
theorem switchSection (g : Map C R) (h : Map A C) (q : Map A R)
    (d : Fiber g D) (j : Fiber q (Kernel.desuspend J)) (l : CoFiber h L)
    (H : ∀ i, A.V i →ₗ[ℤ[G]] R.V (i+1))
    (u : Map (Kernel.desuspend J) D)
    (hu : ∀ i v a, u.app i (j.e i (v,a)) = d.e i (v + H i a,h.app i a))
    (t : CoFiber u T) (p : Map T L)
    (hp : ∀ i y x v a,
        p.app (i+1) (t.e i (d.e (i+1) (y,x),j.e i (v,a))) = l.e i (x,a))
    (simple : torsion p 0) (v : Map L J)
    (hv : ∀ i x a, v.app (i+1) (l.e i (x,a)) = j.e i (-(g.app (i+1) x + H i a),a)) :
    ∃ f : Map L T, torsion f 0 ∧ ∀ i x a,
      f.app (i+1) (l.e i (x,a)) =
        t.e i (d.e (i+1) (0,x),v.app (i+1) (l.e i (x,a))) := by
  obtain ⟨f,hf⟩ := shiftExists (fun i => L.V i →ₗ[ℤ[G]] T.V i)
    (fun i => (t.e i).toLinearMap ∘ₗ
      (( (d.e (i+1)).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ
        LinearMap.fst _ _ _ ∘ₗ (l.e i).symm.toLinearMap).prod (v.app (i+1))))
  have fe (i : ℤ) x a : f (i+1) (l.e i (x,a)) =
      t.e i (d.e (i+1) (0,x),v.app (i+1) (l.e i (x,a))) := by rw [hf]; simp
  have fc : ∀ i z, T.d i (f (i+1) z) = f i (L.d i z) := by
    apply succAll
    intro i z
    obtain ⟨⟨x,a⟩,rfl⟩ := (l.e (i+1)).surjective z
    rw [fe,t.bd,d.bd]
    change t.e i (_, -(-J.d (i+1) (v.app (i+1+1) (l.e (i+1) (x,a))))) = _
    rw [neg_neg,v.comm,hv,hu,l.bd,fe,← map_sub]
    simp [Prod.mk_sub_mk]
  let b : Map L T := ⟨f,fc⟩
  have right : ∀ i z, p.app i (b.app i z) = z := by
    apply succAll
    intro i z
    obtain ⟨⟨x,a⟩,rfl⟩ := (l.e i).surjective z
    change p.app _ (f _ _) = _
    rw [fe,hv,hp]
  obtain ⟨g',⟨s,hs⟩,hr⟩ := (torsionExistsIff _).mp ⟨_,simple⟩
  refine ⟨b,?_,fe⟩
  refine (chainHomotopyProof g' b ?_ 0).mp (chainInverseProof p g' ⟨s,hs⟩ hr simple)
  refine ⟨fun i => s i ∘ₗ b.app i,fun i x => ?_⟩
  have eq := hs i (b.app (i+1) x)
  simp only [identity,comp,LinearMap.id_apply,LinearMap.comp_apply,right,b.comm] at eq
  exact eq

open private idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel

/-- Interchange two based decompositions of four sets of coordinates. -/
private theorem blockExchange {a b c d e f g h n : ℕ}
    (p : ((Fin a → ℤ[G]) × (Fin b → ℤ[G])) ≃ₗ[ℤ[G]] (Fin e → ℤ[G]))
    (q : ((Fin c → ℤ[G]) × (Fin d → ℤ[G])) ≃ₗ[ℤ[G]] (Fin f → ℤ[G]))
    (r : ((Fin a → ℤ[G]) × (Fin c → ℤ[G])) ≃ₗ[ℤ[G]] (Fin g → ℤ[G]))
    (s : ((Fin b → ℤ[G]) × (Fin d → ℤ[G])) ≃ₗ[ℤ[G]] (Fin h → ℤ[G]))
    (t : ((Fin g → ℤ[G]) × (Fin h → ℤ[G])) ≃ₗ[ℤ[G]] (Fin n → ℤ[G]))
    (hp : Standard p) (hq : Standard q) (hr : Standard r) (hs : Standard s)
    (ht : Standard t) :
    ∃ w : ((Fin e → ℤ[G]) × (Fin f → ℤ[G])) ≃ₗ[ℤ[G]] (Fin n → ℤ[G]),
      Standard w ∧ ∀ x y z u, w (p (x,y),q (z,u)) = t (r (x,z),s (y,u)) := by
  let w := (p.symm.prodCongr q.symm).trans
    ((LinearEquiv.prodProdProdComm _ _ _ _ _).trans ((r.prodCongr s).trans t))
  have hw (x y z u) : w (p (x,y),q (z,u)) = t (r (x,z),s (y,u)) := by simp [w]
  obtain ⟨α,pa,pb⟩ := hp
  obtain ⟨β,qc,qd⟩ := hq
  obtain ⟨γ,ra,rc⟩ := hr
  obtain ⟨δ,sb,sd⟩ := hs
  obtain ⟨ε,tg,th⟩ := ht
  refine ⟨w,⟨(Equiv.sumCongr α.symm β.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.sumCongr γ δ).trans ε)),?_,?_⟩,hw⟩
  · intro i
    obtain ⟨i,rfl⟩ := α.surjective i
    rw [← show q (0,0) = 0 from map_zero _]
    cases i with
    | inl j => rw [← pa,hw,ra,Prod.mk_zero_zero,map_zero,tg]; simp
    | inr j => rw [← pb,hw,sb,Prod.mk_zero_zero,map_zero,th]; simp
  · intro i
    obtain ⟨i,rfl⟩ := β.surjective i
    rw [← show p (0,0) = 0 from map_zero _]
    cases i with
    | inl j => rw [← qc,hw,rc,Prod.mk_zero_zero,map_zero,tg]; simp
    | inr j => rw [← qd,hw,sd,Prod.mk_zero_zero,map_zero,th]; simp

/-- The distinguished cone map for a specified chain homotopy. -/
theorem transferMap (g : Map C R) (h : Map A C) (q : Map A R)
    (d : Fiber g D) (j : Fiber q (Kernel.desuspend J))
    (H : ∀ i, A.V i →ₗ[ℤ[G]] R.V (i+1))
    (hh : ∀ i a, q.app (i+1) a = g.app (i+1) (h.app (i+1) a) +
      R.d (i+1) (H (i+1) a) + H i (A.d i a)) :
    ∃ u : Map (Kernel.desuspend J) D,
      ∀ i v a, u.app i (j.e i (v,a)) = d.e i (v + H i a,h.app i a) := by
  let w (i : ℤ) := (d.e i).toLinearMap ∘ₗ
    (((LinearMap.fst _ _ _) + H i ∘ₗ LinearMap.snd _ _ _).prod
      (h.app i ∘ₗ LinearMap.snd _ _ _)) ∘ₗ (j.e i).symm.toLinearMap
  have eq (i : ℤ) v a : w i (j.e i (v,a)) = d.e i (v+H i a,h.app i a) := by simp [w]
  refine ⟨⟨w,?_⟩,eq⟩
  intro i x
  obtain ⟨⟨v,a⟩,rfl⟩ := (j.e (i+1)).surjective x
  rw [eq,d.bd,j.bd,eq,h.comm,hh,map_add]
  congr 2
  abel

/-- Cancellation with the coordinate projection retained. -/
theorem markedProjection (g : Map C R) (h : Map A C) (q : Map A R)
    (d : Fiber g D) (j : Fiber q (Kernel.desuspend J)) (l : CoFiber h L)
    (H : ∀ i, A.V i →ₗ[ℤ[G]] R.V (i+1))
    (u : Map (Kernel.desuspend J) D)
    (hu : ∀ i v a, u.app i (j.e i (v,a)) = d.e i (v + H i a,h.app i a))
    (t : CoFiber u T) :
    ∃ p : Map T L, torsion p 0 ∧ ∀ i y x v a,
      p.app (i+1) (t.e i (d.e (i+1) (y,x),j.e i (v,a))) = l.e i (x,a) := by
  obtain ⟨I,⟨c⟩⟩ := Kernel.existsFiberProof (identity R)
  choose w hw he using fun i : ℤ => blockExchange (c.e (i+1)) (l.e i)
    (d.e (i+1)) (j.e i) (t.e i) (c.basis _) (l.basis _) (d.basis _) (j.basis _) (t.basis _)
  obtain ⟨e,ee⟩ := shiftExists (fun i => (I.V i × L.V i) ≃ₗ[ℤ[G]] T.V i) w
  have coord (i : ℤ) y v x a : e (i+1) (c.e (i+1) (y,v),l.e i (x,a)) =
      t.e i (d.e (i+1) (y,x),j.e i (v,a)) := by rw [ee,he]
  have incl : ∀ i z, T.d i (e (i+1) (z,0)) = e i (I.d i z,0) := by
    apply succAll
    intro i z
    obtain ⟨⟨y,v⟩,rfl⟩ := (c.e (i+1+1)).surjective z
    rw [← show l.e (i+1) (0,0) = 0 from map_zero _,coord,t.bd,c.bd,d.bd,j.bd,hu,
      ← map_sub,← map_neg (j.e i),← show l.e i (0,0) = 0 from map_zero _,coord]
    simp [identity,Prod.neg_mk,sub_eq_neg_add,add_comm]
  have proj : ∀ i z b, ((e i).symm (T.d i (e (i+1) (z,b)))).2 = L.d i b := by
    apply succAll
    intro i z b
    obtain ⟨⟨y,v⟩,rfl⟩ := (c.e (i+1+1)).surjective z
    obtain ⟨⟨x,a⟩,rfl⟩ := (l.e (i+1)).surjective b
    rw [coord,t.bd,d.bd,j.bd,hu,← map_sub,← map_neg (j.e i),Prod.mk_sub_mk,Prod.neg_mk,
      ← coord,LinearEquiv.symm_apply_apply,l.bd]
  let s : Seq I T L := ⟨e,by apply succAll; intro i; rw [ee]; exact hw i,incl,proj⟩
  refine ⟨s.quot,Kernel.deletionProof _ (idZero R) c s,?_⟩
  intro i y x v a
  rw [← coord]
  simp [Seq.quot,s]

end Residual

section Correction
variable {s B R L D : Arrow G} {V : Chains G}

/-- Read the target part of a cofiber boundary in cellular coordinates. -/
theorem pullCoordinates {U : Chains G} (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (q : SmoothPDSpec.Dual (2*k+1) B.dst U) (u : Map U V) (hu : Pull p q B.chain u)
    (a : U.V ((k : ℤ)+1)) (ha : U.d k a = 0) :
    ∃ z : B.dst.V k,
      (∀ l : Fin (B.dst.r ((k : ℤ)+1)),
        (∑ j, z j * DeckSpec.bar (B.dst.d k (Pi.single l 1) j)) = 0) ∧
      (∀ i, u.app ((k : ℤ)+1) a (p.index k ((k : ℤ)+1) (by omega) i) =
        ∑ j, z j * DeckSpec.bar (B.chain.app k (Pi.single i 1) j)) := by
  let e := q.index k ((k : ℤ)+1) (by omega)
  refine ⟨fun j => a (e j),?_,?_⟩
  · intro l
    have h := KernelDuality.ev_d q k k (by omega) a (Pi.single l 1)
    rw [ha] at h
    have eq := congrArg (fun z => SmoothPD.Adjoint.sign ((k : ℤ)+1) • z) h.symm
    rw [smul_smul,SmoothPD.Adjoint.sign_sq,one_smul] at eq
    simpa [KernelDuality.ev,e] using eq
  · intro i
    rw [SmoothCapTorsion.row_apply (u.app ((k : ℤ)+1)),← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ => congrArg (a (e j) * ·) (hu k _ (by omega) j i)

end Correction

section Marked
open private idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
variable {A C R J L N W : Chains G}

/-- Retain the inclusion of the fibre when splitting the triangle. -/
theorem splitInclusion (s : Seq D N J) (v : Map F J) (hv : torsion v 0)
    (hF : Stalk F 1) (hd : Subsingleton (homology D 0)) :
    ∃ (W : Chains G) (r : Seq D W F) (f : Map W N),
      (∀ i x y, W.d i (r.e (i+1) (x,y)) = r.e i (D.d i x,0)) ∧
      torsion f 0 ∧ (∀ i x, f.app i (r.e i (x,0)) = s.e i (x,0)) ∧
      ∀ i x y, ((s.e i).symm (f.app i (r.e i (x,y)))).2 = v.app i y := by
  obtain ⟨W,r,b,flat,_,hb⟩ := ConeSwitch.splitVertices s v hv hF hd
  let t := fun i => ((inc s).app i ∘ₗ LinearMap.fst _ _ _ +
    b.app i ∘ₗ (r.e i).toLinearMap ∘ₗ LinearMap.inr _ _ _ ∘ₗ LinearMap.snd _ _ _) ∘ₗ (r.e i).symm.toLinearMap
  have ht (i : ℤ) x y : t i (r.e i (x,y)) = s.e i (x,0) + b.app i (r.e i (0,y)) := by
    simp [t,inc]
  have comm (i : ℤ) z : N.d i (t (i+1) z) = t i (W.d i z) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (r.e (i+1)).surjective z
    rw [ht,map_add,s.inc,b.comm,flat,flat,ht,map_zero]
  let f : Map W N := ⟨t,comm⟩
  have hi (i : ℤ) x : f.app i (r.e i (x,0)) = s.e i (x,0) := by
    simp [f,ht,Prod.mk_zero_zero]
  have hp (i : ℤ) x y : ((s.e i).symm (f.app i (r.e i (x,y)))).2 = v.app i y := by
    simp [f,ht,hb]
  refine ⟨W,r,f,flat,?_,hi,hp⟩
  simpa using triangular r s (identity D) f v hi hp (idZero D) hv

theorem sectionHomotopy (p : Map N L) (b : Map L N) (hp : torsion p 0)
    (hb : ∀ i x, p.app i (b.app i x) = x) :
    Homotopic (comp b p) (identity N) := by
  obtain ⟨g,⟨s,hs⟩,_⟩ := (torsionExistsIff p).mp ⟨_,hp⟩
  refine ⟨fun i => s i - s i ∘ₗ b.app i ∘ₗ p.app i,?_⟩
  intro i x
  have h := hs i x
  have h' := hs i (b.app _ (p.app _ x))
  simp only [comp,identity,LinearMap.id_apply,LinearMap.comp_apply,hb,b.comm,p.comm] at h h'
  simp only [comp,identity,LinearMap.id_apply,LinearMap.comp_apply,LinearMap.sub_apply,map_sub]
  exact h.trans (by nth_rw 1 [h']; abel)

theorem homAround {X Y : Chains G} (a : Map X W) (b : Map N Y)
    {p q : Map W N} (h : Homotopic p q) :
    Homotopic (comp b (comp p a)) (comp b (comp q a)) := by
  obtain ⟨s,hs⟩ := h
  refine ⟨fun i => b.app (i+1) ∘ₗ s i ∘ₗ a.app i,fun i x => ?_⟩
  simp only [comp,LinearMap.comp_apply,hs,map_add,a.comm,b.comm]

/-- Projection onto the cofiber of pullback, with its restriction to D fixed. -/
theorem markedSplit (g : Map C R) (h : Map A C) (q : Map A R)
    (d : Fiber g D) (j : Fiber q (Kernel.desuspend J)) (l : CoFiber h L)
    (H : ∀ i, A.V i →ₗ[ℤ[G]] R.V (i+1))
    (hh : ∀ i a, q.app (i+1) a = g.app (i+1) (h.app (i+1) a) +
      R.d (i+1) (H (i+1) a) + H i (A.d i a))
    (z : Map L J)
    (hz : ∀ i x a, z.app (i+1) (l.e i (x,a)) = j.e i (-(g.app (i+1) x + H i a),a))
    (v : Map F J) (hv : torsion v 0)
    (hF : Stalk F 1) (hd : Subsingleton (homology D 0)) :
    ∃ (W : Chains G) (r : Seq D W F) (f : Map W L),
      (∀ i x y, W.d i (r.e (i+1) (x,y)) = r.e i (D.d i x,0)) ∧
      torsion f 0 ∧ (∀ i y x,
        f.app (i+1) (r.e (i+1) (d.e (i+1) (y,x),0)) = l.e i (x,0)) ∧
        Homotopic (comp z f) (comp v r.quot) := by
  obtain ⟨u,hu⟩ := transferMap g h q d j H hh
  obtain ⟨N,⟨t⟩⟩ := KernelDuality.cofiber_exists u
  obtain ⟨p,hp,ep⟩ := markedProjection g h q d j l H u hu t
  obtain ⟨e,he⟩ := shiftExists (fun i => (D.V i × J.V i) ≃ₗ[ℤ[G]] N.V i) t.e
  have seq : ∃ s : Seq D N J, ∀ i, s.e (i+1) = t.e i := by
    refine ⟨⟨e,?_,?_,?_⟩,he⟩
    · apply succAll
      intro i
      rw [he]
      exact t.basis i
    · apply succAll
      intro i x
      rw [he,he,t.bd]
      simp
    · apply succAll
      intro i x y
      rw [he,he,t.bd,LinearEquiv.symm_apply_apply]
      simp [Kernel.desuspend]
  obtain ⟨s,hs⟩ := seq
  obtain ⟨W,r,f,flat,hf,hi,hv'⟩ := splitInclusion s v hv hF hd
  obtain ⟨b,_,eb⟩ := switchSection g h q d j l H u hu t p ep hp z hz
  have right : ∀ i x, p.app i (b.app i x) = x := by
    apply succAll
    intro i x
    obtain ⟨⟨x,a⟩,rfl⟩ := (l.e i).surjective x
    rw [eb,hz,ep]
  have read : ∀ i x, s.quot.app i (b.app i x) = z.app i x := by
    apply succAll
    intro i x
    obtain ⟨⟨x,a⟩,rfl⟩ := (l.e i).surjective x
    rw [eb]
    simp [Seq.quot,hs]
  have vert (i : ℤ) x : s.quot.app i (f.app i x) = v.app i (r.quot.app i x) := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (r.e i).surjective x
    simp [Seq.quot,hv']
  refine ⟨W,r,comp p f,flat,by simpa using chainCompositionProof _ _ _ _ hf hp,?_,
    ?_⟩
  · intro i y x
    simpa only [comp,LinearMap.comp_apply,hi,hs,Prod.mk_zero_zero,map_zero] using
      (show p.app (i+1) (t.e i (d.e (i+1) (y,x),0)) = l.e i (x,0) by
        simpa only [Prod.mk_zero_zero,map_zero] using ep i y x 0 0)
  · obtain ⟨a,ha⟩ := homAround f s.quot (sectionHomotopy p b hp right)
    refine ⟨a,fun i x => ?_⟩
    simpa only [comp,identity,LinearMap.id_apply,LinearMap.comp_apply,read,vert] using ha i x

end Marked

section MiddleProjection
variable {B D : Arrow G} {U V L W H : Chains G}

theorem cofiberPure (u : Map U V) (l : CoFiber u L) (i : ℤ)
    (x : V.V (i+1)) (hx : V.d i x = 0) :
    L.d i (l.e i (x,0)) = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, i = n+1 := ⟨i-1,by omega⟩
  rw [l.bd,hx]
  simp

/-- Projecting the homotopy inverse on a pure cycle gives exactly a
pullback of a closed target cochain plus an internal boundary. -/
theorem inverseProjection (hk : 2 ≤ k)
    (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (q : SmoothPDSpec.Dual (2*k+1) B.dst U)
    (u : Map U V) (hu : Pull p q B.chain u) (l : CoFiber u L)
    (cap : Map V D.src) (d : Fiber (comp D.chain cap) H)
    (r : Seq H W F) (hF : Stalk F 1) (f : Map W L)
    (hf : ∀ i y x, f.app (i+1) (r.e (i+1) (d.e (i+1) (y,x),0)) = l.e i (x,0))
    (g : Map L W) (hg : Homotopic (comp f g) (identity L))
    (x : V.V ((k : ℤ)+1)) (hx : V.d k x = 0) :
    ∃ (z : B.dst.V k) (pull : V.V ((k : ℤ)+1)) (w : D.src.V ((k : ℤ)+1+1)),
      (∀ l : Fin (B.dst.r ((k : ℤ)+1)),
        (∑ j, z j * DeckSpec.bar (B.dst.d k (Pi.single l 1) j)) = 0) ∧
      (∀ i, pull (p.index k ((k : ℤ)+1) (by omega) i) =
        ∑ j, z j * DeckSpec.bar (B.chain.app k (Pi.single i 1) j)) ∧
      cap.app ((k : ℤ)+1) ((d.e _).symm
        ((r.e _).symm (g.app ((k : ℤ)+1) (l.e k (x,0)))).1).2 =
        cap.app ((k : ℤ)+1) (x + pull) + D.src.d ((k : ℤ)+1) w := by
  obtain ⟨s,hs⟩ := hg
  have eq := hs k (l.e k (x,0))
  simp only [comp,identity,LinearMap.comp_apply,LinearMap.id_apply,cofiberPure u l _ x hx,map_zero,
    add_zero] at eq
  obtain ⟨⟨a,b⟩,he⟩ := (r.e _).surjective (g.app ((k : ℤ)+1) (l.e k (x,0)))
  obtain ⟨⟨y,v⟩,rfl⟩ := (d.e _).surjective a
  rw [hF.zero _ (by omega) b] at he
  obtain ⟨⟨w,t⟩,ht⟩ := (l.e ((k : ℤ)+1)).surjective (s _ (l.e k (x,0)))
  rw [← he,hf,← ht,l.bd,← map_add,(l.e _).injective.eq_iff,Prod.mk_add_mk,
    Prod.mk.injEq,zero_add] at eq
  obtain ⟨z,hz,hpull⟩ := pullCoordinates p q u hu t (neg_eq_zero.mp eq.2.symm)
  refine ⟨z,u.app _ t,cap.app _ (-w),hz,hpull,?_⟩
  rw [← he,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,cap.comm,← map_add,
    map_neg]
  apply congrArg
  rw [eq.1]
  abel

end MiddleProjection

section Normalization
open SmoothPD.Adjoint

/-- Normalize the signed-to-unsigned change to be positive at degree k+1. -/
theorem normalize (p : SmoothPDSpec.Dual (2*k+1) B T)
    (q : Dual (2*(k : ℤ)+1) B E) :
    ∃ b : Map T E, torsion b 0 ∧ (∀ x y,
      evalAt (q.index k ((k : ℤ)+1) (by omega)) x (b.app ((k : ℤ)+1) y) =
      evalAt (p.index k ((k : ℤ)+1) (by omega)) x y) ∧
      ∀ x y, Quadratic.bar (evalAt (q.index (2*k : ℕ) 1 (by omega)) x (b.app 1 y)) =
        sign ((k : ℤ) - ((k : ℤ)+1)/2) • ev (p.index (2*k : ℕ) 1 (by omega)) y x := by
  let n := 2*(k : ℤ)+1
  let δ := fun j : ℤ => (n-j+1)/2 - ((k : ℤ)+1)/2
  let σ := fun j : ℤ => (p.index (n-j) j (by dsimp [n]; omega)).symm.trans
    (q.index (n-j) j (by dsimp [n]; omega))
  let f := fun j => KernelDuality.signed (G := G) (σ j) (fun _ => δ j)
  have he (i j : ℤ) (h : i+j=n) (x : B.V i) (y : T.V j) :
      ev (q.index i j h) (f j y) x =
        sign (δ j) • ev (p.index i j (by dsimp [n] at h; omega)) y x := by
    obtain rfl : i = n-j := by omega
    unfold ev
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hh := KernelDuality.signed_app (G := G) (σ j) (fun _ => δ j) y
      (p.index (n-j) j (by dsimp [n]; omega) l)
    simp only [σ,Equiv.trans_apply,Equiv.symm_apply_apply] at hh
    rw [← smul_mul_assoc,show f j y _ = _ from hh]
  have comm (j : ℤ) (y : T.V (j+1)) : E.d j (f (j+1) y) = f j (T.d j y) := by
    let i := n-j-1
    apply eval_ext (q.index (i+1) j (by dsimp [i,n]; omega))
    intro x
    apply Quadratic.bar.injective
    rw [← q.adj i j (by dsimp [i,n]; omega),barEvaluation,barEvaluation,he,he,
      KernelDuality.ev_d p i j (by dsimp [i,n]; omega),smul_smul,sign_mul]
    have es : δ j + (i+1) = δ (j+1) + (δ j + ((k : ℤ)+1)/2 + (δ j + ((k : ℤ)+1)/2)) := by
      dsimp [δ,i]; omega
    rw [es,← sign_mul,← sign_mul,sign_sq,mul_one]
  refine ⟨⟨f,comm⟩,KernelDuality.signed_simple _ (fun i => ⟨σ i,fun _ => δ i,rfl⟩),?_,?_⟩
  case refine_2 =>
    intro x y
    rw [barEvaluation]
    have hh := he (2*k : ℕ) 1 (by dsimp [n]) x y
    rw [show δ 1 = (k : ℤ) - ((k : ℤ)+1)/2 by dsimp [δ,n];omega] at hh
    exact hh
  intro x y
  apply Quadratic.bar.injective
  rw [barEvaluation,barEvaluation]
  have hh := he k ((k : ℤ)+1) (by dsimp [n];omega) x y
  rw [show δ ((k : ℤ)+1) = 0 by dsimp [δ,n]; omega,show sign 0 = 1 by rfl,one_smul] at hh
  exact hh

end Normalization

section Construction
open private idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
variable {B D : Arrow G} {U V L H W : Chains G}

/-- Invert both changes of model, retaining the homotopy on L. -/
theorem invertModels (f : Map W L) (b : Map L E) (hf : torsion f 0) (hb : torsion b 0) :
    ∃ g : Map E W, torsion g 0 ∧ Homotopic (comp f (comp g b)) (identity L) := by
  obtain ⟨a,ha,⟨s,hs⟩⟩ := (torsionExistsIff f).mp ⟨_,hf⟩
  obtain ⟨c,⟨t,ht⟩,hc⟩ := (torsionExistsIff b).mp ⟨_,hb⟩
  refine ⟨comp a c,?_,⟨fun i => t i + s i ∘ₗ (comp c b).app i,?_⟩⟩
  · simpa using chainCompositionProof _ _ _ _ (chainInverseProof b c ⟨t,ht⟩ hc hb)
      (chainInverseProof f a ha ⟨s,hs⟩ hf)
  intro i x
  have h := hs i ((comp c b).app (i+1) x)
  rw [(comp c b).comm] at h
  have e := ht i x
  simp only [identity,comp,LinearMap.id_apply,LinearMap.comp_apply,LinearMap.add_apply,
    map_add] at h e ⊢
  exact e.trans (by nth_rw 1 [h]; abel)

/-- Normalize the comparison in degree k+1. At degree one the target
contribution drops out when either the cochain or the chain has zero
target coordinate. These two cases are used separately below. -/
theorem dualCofiber (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (q : SmoothPDSpec.Dual (2*k+1) B.dst U) :
    ∃ (u : Map U V) (L E : Chains G) (l : CoFiber u L)
      (a : Dual (2*(k : ℤ)+1) B.ker E) (b : Map L E),
      Pull p q B.chain u ∧ torsion b 0 ∧ (∀ x v w,
        evalAt (a.index k ((k : ℤ)+1) (by omega)) (B.model.e k (v,w))
          (b.app ((k : ℤ)+1) (l.e k (x,0))) =
          evalAt (p.index k ((k : ℤ)+1) (by omega)) w x) ∧
      ∀ x y v w, y = 0 ∨ v = 0 →
        Quadratic.bar (evalAt (a.index (2*k : ℕ) 1 (by omega))
          (B.model.e (2*k : ℕ) (v,w)) (b.app 1 (l.e 0 (x,y)))) =
          SmoothPD.Adjoint.sign ((k : ℤ) - ((k : ℤ)+1)/2) •
            KernelDuality.ev (p.index (2*k : ℕ) 1 (by omega)) x w := by
  obtain ⟨u,L,T,l,J,t,hu,ht,et⟩ := KernelDuality.dualModel B.chain B.model p q
  obtain ⟨E,a,_,_⟩ := ConeSwitch.unsigned J
  rw [show ((2*k+1 : ℕ) : ℤ) = 2*(k : ℤ)+1 by omega] at a
  obtain ⟨f,hf,ef,top⟩ := normalize J a
  refine ⟨u,L,E,l,a,comp f t,hu,by simpa using chainCompositionProof _ _ _ _ ht hf,?_,?_⟩
  case refine_2 =>
    intro x y v w h
    simp only [comp,LinearMap.comp_apply,top]
    apply congrArg
    have eh := et (2*k : ℕ) 0 (by omega) x y v w
    rcases h with rfl|rfl <;>
      simp only [Pi.zero_apply,map_zero,mul_zero,zero_mul,Finset.sum_const_zero,smul_zero,
        add_zero] at eh <;> exact eh
  intro x v w
  simp only [comp,LinearMap.comp_apply,ef]
  apply Quadratic.bar.injective
  rw [barEvaluation,barEvaluation]
  simpa only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,smul_zero,add_zero,
    KernelDuality.ev] using et k k (by omega) x 0 v w

theorem pushSplit (r : Seq H W F)
    (flat : ∀ i x y, W.d i (r.e (i+1) (x,y)) = r.e i (H.d i x,0))
    (hF : Stalk F 1) (a : Map H D.ker) (ha : torsion a 0) :
    ∃ (Z : Chains G) (s : Seq D.ker Z F) (f : Map W Z),
      (∀ i x y, Z.d i (s.e (i+1) (x,y)) = s.e i (D.ker.d i x,0)) ∧
      torsion f 0 ∧ ∀ i x y, f.app i (r.e i (x,y)) = s.e i (a.app i x,y) := by
  obtain ⟨Z,s,bd⟩ := sumWithStalk D.ker hF
  let t := fun i => (s.e i).toLinearMap ∘ₗ
    ((a.app i).prodMap LinearMap.id) ∘ₗ (r.e i).symm.toLinearMap
  have eq (i : ℤ) x y : t i (r.e i (x,y)) = s.e i (a.app i x,y) := by simp [t]
  have comm (i : ℤ) z : Z.d i (t (i+1) z) = t i (W.d i z) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (r.e (i+1)).surjective z
    rw [eq,bd,flat,eq,a.comm]
  let f : Map W Z := ⟨t,comm⟩
  refine ⟨Z,s,f,bd,?_,eq⟩
  simpa using triangular r s a f (identity F) (fun i x => eq i x 0)
    (by intro i x y; simp [f,eq,identity]) ha (idZero F)

end Construction

section MiddleSwitch
variable {B D : Arrow G} {U V L H W A Q S : Chains G}

def MiddleCap (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (cap : Map V D.src) (a : Switch T B.ker D.ker k) : Prop :=
  ∀ x : V.V ((k : ℤ)+1), V.d k x = 0 →
    (∃ y, SeamTopSpec.Pure a p k ((k : ℤ)+1) (by omega) x y) ∧
    ∀ y, SeamTopSpec.Pure a p k ((k : ℤ)+1) (by omega) x y → Corrected a p cap x y

/-- Transport the correction through the chosen inverse on the entire cofiber. -/
theorem transportCorrection {L W J : Chains G}
    (f : Map W L) (g : Map L W) (z : Map L J) (t : Map W J)
    (hg : Homotopic (comp f g) (identity L)) (h : Homotopic (comp z f) t) :
    Homotopic (comp t g) z := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := h
  refine ⟨fun i => z.app (i+1) ∘ₗ a i - b i ∘ₗ g.app i,fun i x => ?_⟩
  have he := congrArg (z.app (i+1)) (ha i x)
  have ht := hb i (g.app (i+1) x)
  simp only [comp,identity,LinearMap.id_apply,LinearMap.comp_apply,map_add,g.comm] at he ht
  simp only [comp,LinearMap.comp_apply,LinearMap.sub_apply,map_sub,z.comm,ht]
  exact he.trans (by abel)

abbrev makeSwitch {Z : Chains G} (dual : Dual (2*(k : ℤ)+1) B.ker E)
    (vertex : Dual (2*(k : ℤ)+1) T F)
    (t : Seq D.ker Z F) (bd : ∀ i x y, Z.d i (t.e (i+1) (x,y)) = t.e i (D.ker.d i x,0))
    (w : Map E Z) (hw : torsion w 0) : Switch T B.ker D.ker k :=
  ⟨E,F,Z,dual,vertex,t,bd,w,hw,(torsionExistsIff w).mp ⟨_,hw⟩⟩

/-- Keep the specified vertex coordinates, naturality homotopy and its
correction so geometric calculations can use these very representatives. -/
theorem switchWithCoordinates {J : Chains G} (hk : 2 ≤ k)
    (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (q : SmoothPDSpec.Dual (2*k+1) B.dst U)
    (cap : Map V D.src) (hc : torsion cap 0)
    (hd : ∀ i : ℤ, i ≤ k → Subsingleton (homology D.ker i))
    (u : Map U V) (hu : Pull p q B.chain u) (l : CoFiber u L)
    (dual : Dual (2*(k : ℤ)+1) B.ker E) (b : Map L E) (hb : torsion b 0)
    (eb : ∀ x v w, evalAt (dual.index k ((k : ℤ)+1) (by omega)) (B.model.e k (v,w))
      (b.app ((k : ℤ)+1) (l.e k (x,0))) = evalAt (p.index k ((k : ℤ)+1) (by omega)) w x)
    (target : Map U D.dst) (j : Fiber target (Kernel.desuspend J))
    (vertex : Dual (2*(k : ℤ)+1) T F) (hF : Stalk F 1) (v : Map F J) (hv : torsion v 0)
    (K : ∀ i, U.V i →ₗ[ℤ[G]] D.dst.V (i+1))
    (hK : ∀ i a, target.app (i+1) a =
      D.chain.app (i+1) (cap.app (i+1) (u.app (i+1) a)) +
        D.dst.d (i+1) (K (i+1) a) + K i (U.d i a))
    (z : Map L J) (hz : ∀ i x a, z.app (i+1) (l.e i (x,a)) =
      j.e i (-(D.chain.app (i+1) (cap.app (i+1) x) + K i a),a)) :
    ∃ (Z : Chains G) (t : Seq D.ker Z F)
      (bd : ∀ i x y, Z.d i (t.e (i+1) (x,y)) = t.e i (D.ker.d i x,0))
      (w : Map E Z) (hw : torsion w 0),
      let sw : Switch T B.ker D.ker k := makeSwitch dual vertex t bd w hw
      MiddleCap p cap sw ∧ Homotopic (comp v (comp sw.lastMap b)) z := by
  obtain ⟨H,⟨d⟩⟩ := Kernel.existsFiberProof (comp D.chain cap)
  let a := KernelDuality.forward cap D.chain D.model d
  have ha : torsion a 0 := KernelDuality.forward_simple cap D.chain D.model d hc
  obtain ⟨a',hl,_⟩ := (torsionExistsIff a).mp ⟨_,ha⟩
  have below : Below D.ker (k+1) := fun i hi => (ConeSwitch.exactIff _ _).mpr (hd _ (by omega))
  have h0 : Subsingleton (homology H 0) :=
    (ConeSwitch.exactIff H (-1)).mp (transfer a a' hl (bottom below (-1) (by omega))).exactAt
  obtain ⟨W,r,f,flat,hf,ef,h⟩ := markedSplit _ _ _ d j l K hK z hz v hv hF h0
  obtain ⟨g,hg,ig⟩ := invertModels f b hf hb
  obtain ⟨Z,t,w,bd,hw,ew⟩ := pushSplit (D := D) r flat hF a ha
  have simple : torsion (comp w g) 0 := by simpa using chainCompositionProof _ _ _ _ hg hw
  let sw : Switch T B.ker D.ker k := makeSwitch dual vertex t bd (comp w g) simple
  refine ⟨Z,t,bd,comp w g,simple,?_,?_⟩
  case refine_2 =>
    have eq (i : ℤ) x : t.quot.app i (w.app i x) = r.quot.app i x := by
      obtain ⟨⟨a,b⟩,rfl⟩ := (r.e i).surjective x
      simp [Seq.quot,ew]
    obtain ⟨o,ho⟩ := transportCorrection f (comp g b) z (comp v r.quot) ig h
    refine ⟨o,fun i x => ?_⟩
    simpa only [sw,makeSwitch,Switch.lastMap,comp,LinearMap.comp_apply,eq] using ho i x
  intro x hx
  have pure : SeamTopSpec.Pure sw p k ((k : ℤ)+1) (by omega) x
      (b.app ((k : ℤ)+1) (l.e k (x,0))) := by
    constructor
    · apply (out_zero E k _).mpr
      rw [b.comm,cofiberPure u l k x hx,map_zero]
    intro v w
    rw [sub_self, show SeamTopSpec.sign 0 = 1 from rfl, one_smul]
    exact (barEvaluation _ _ _).symm.trans
      ((congrArg Quadratic.bar (eb x v w)).trans (barEvaluation _ _ _))
  refine ⟨⟨_,pure⟩,?_⟩
  intro y hy
  have eq : y = b.app ((k : ℤ)+1) (l.e k (x,0)) := by
    apply KernelDuality.ev_ext (dual.index k ((k : ℤ)+1) (by omega))
    intro z
    obtain ⟨⟨v,z⟩,rfl⟩ := (B.model.e k).surjective z
    exact (hy.2 v z).trans (pure.2 v z).symm
  obtain ⟨z,pull,w',hz,hp,ep⟩ :=
    inverseProjection hk p q u hu l cap d r hF f ef (comp g b) ig x hx
  refine ⟨z,pull,w',hz,hp,?_⟩
  change ((D.model.e _).symm ((t.e _).symm (w.app _ (g.app _ y))).1).2 =
    cap.app _ (x + pull) + D.src.d _ w'
  rw [eq]
  simp only [comp,LinearMap.comp_apply] at ep
  obtain ⟨⟨z₁,z₂⟩,ez⟩ := (r.e _).surjective (g.app ((k : ℤ)+1) (b.app _ (l.e k (x,0))))
  obtain ⟨⟨v₁,v₂⟩,rfl⟩ := (d.e _).surjective z₁
  rw [← ez,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at ep
  rw [← ez,ew,LinearEquiv.symm_apply_apply]
  dsimp only [a]
  rw [KernelDuality.forward_eq,LinearEquiv.symm_apply_apply]
  exact ep

end MiddleSwitch

/-- It suffices to verify the marked coefficients on cycles of the signed
cofiber model. The inverse transports the resulting homotopy to the dual. -/
theorem adjointFromModel {L : Chains G} (sw : Switch T B D k) (hF : Stalk sw.F 1) (u : Map T B)
    (hd : ∀ i : ℤ, i ≤ k → Subsingleton (homology D i))
    (b : Map L sw.E) (hb : torsion b 0)
    (test : ∀ y, L.d 0 y = 0 → ∀ t,
      Quadratic.bar (sw.lastMap.app (0+1) (b.app (0+1) y)
        (sw.vertices.index (2*k : ℕ) (0+1) (by omega) t)) =
      evalAt (sw.dual.index (2*k : ℕ) (0+1) (by omega))
        (u.app (2*k : ℕ) (Pi.single t 1)) (b.app (0+1) y)) :
    sw.adjoint u := by
  obtain ⟨c,_,s,hs⟩ := (torsionExistsIff b).mp ⟨_,hb⟩
  obtain ⟨l,hl⟩ := transposeExists sw.vertices sw.dual u
  apply adjointOfCycles sw hF u hd
  intro x hx t
  have eq := hs 0 x
  simp only [comp,identity,LinearMap.comp_apply,LinearMap.id_apply,hx,map_zero,add_zero] at eq
  have fixed (f : Map sw.E sw.F) :
      f.app (0+1) x = f.app (0+1) (b.app (0+1) (c.app (0+1) x)) := by
    nth_rw 1 [eq]
    rw [map_add,← f.comm,hF.zero (0+1+1) (by decide) (f.app (0+1+1) _),map_zero,add_zero]
  rw [fixed sw.lastMap,← hl,fixed l,hl]
  exact test _ (by rw [c.comm,hx,map_zero]) t

section VertexInclusion
open Subdivision (initial emptyChains)
open ConeSwitch (Suspension)
open private unshift shiftedFiber from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Tubes
open private idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
variable {Q A R J I : Chains G}

/-- A based exact sequence with simply contractible quotient has simple
inclusion in the specified coordinates. -/
theorem simpleInclusion (s : Seq F J I) (hi : torsion (initial I) 0) :
    torsion (inc s) 0 := by
  let e : Seq F F (emptyChains G) := {
    e := fun i => show (F.V i × (Fin 0 → ℤ[G])) ≃ₗ[ℤ[G]] F.V i from LinearEquiv.prodUnique
    basis := fun i => ⟨Equiv.sumEmpty (Fin (F.r i)) (Fin 0),fun _ => rfl,fun j => Fin.elim0 j⟩
    inc := fun _ _ => rfl
    proj := fun _ _ _ => funext fun i => Fin.elim0 i }
  have hp (i : ℤ) x y : ((s.e i).symm ((inc s).app i (e.e i (x,y)))).2 =
      (initial I).app i y := by
    change ((s.e i).symm (s.e i (x,0))).2 = 0
    rw [LinearEquiv.symm_apply_apply]
  simpa using triangular e s (identity F) (inc s) (initial I) (fun _ _ => rfl)
    hp (idZero F) hi

/-- Keep each suspended vertex as a literal inclusion into the cone
of the quotient. Its cokernel is the cone of the identity of R. -/
theorem vertexInclusion (s : Seq Q A R) (t : Suspension Q F)
    (j : Fiber s.quot (Kernel.desuspend J)) :
    ∃ v : Map F J, torsion v 0 ∧
      ∀ i a, v.app (i+1) (t.e i a) = j.e i (0,s.e i (a,0)) := by
  obtain ⟨I,u,hu⟩ := ConeSwitch.identityCone R
  let a (i : ℤ) := ((t.e i).symm.prodCongr (u.e i).symm).trans
    ((LinearEquiv.prodAssoc _ _ _ _).symm.trans
      (((LinearEquiv.prodComm _ _ _).prodCongr (LinearEquiv.refl _ _)).trans
        ((LinearEquiv.prodAssoc _ _ _ _).trans
          (((LinearEquiv.refl _ _).prodCongr (s.e i)).trans (j.e i)))))
  obtain ⟨e,he⟩ := shiftExists (fun i => (F.V i × I.V i) ≃ₗ[ℤ[G]] J.V i) a
  have eq (i : ℤ) x y z :
      e (i+1) (t.e i x,u.e i (y,z)) = j.e i (y,s.e i (x,z)) := by
    rw [he]
    simp [a]
    exact ⟨rfl,rfl,rfl⟩
  have zero (i : ℤ) x : e (i+1) (t.e i x,0) = j.e i (0,s.e i (x,0)) := by
    simpa only [Prod.mk_zero_zero,map_zero] using eq i x 0 0
  have std : ∀ i, Standard (e i) := by
    apply succAll
    intro i
    obtain ⟨α,hα⟩ := t.basis i
    obtain ⟨β,hl,hr⟩ := u.basis i
    obtain ⟨γ,gl,gr⟩ := s.basis i
    obtain ⟨δ,dl,dr⟩ := j.basis i
    let σ := (Equiv.sumCongr α.symm β.symm).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
          ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) γ).trans δ))))
    refine ⟨σ,?_,?_⟩
    · intro k
      obtain ⟨k,rfl⟩ := α.surjective k
      rw [← hα,zero,gl,dr]
      simp [σ]
    · intro k
      obtain ⟨k,rfl⟩ := β.surjective k
      rw [← map_zero (t.e i)]
      cases k with
      | inl k => rw [← hl,eq,Prod.mk_zero_zero,map_zero,dl]; simp [σ]
      | inr k => rw [← hr,eq,gr,dr]; simp [σ]
  have incl : ∀ i x, J.d i (e (i+1) (x,0)) = e i (F.d i x,0) := by
    apply succAll
    intro i x
    obtain ⟨x,rfl⟩ := (t.e (i+1)).surjective x
    rw [zero,unshift j,t.bd,zero,s.inc]
    simp [Seq.quot,← map_neg]
  have proj : ∀ i x y, ((e i).symm (J.d i (e (i+1) (x,y)))).2 = I.d i y := by
    apply succAll
    intro i x y
    obtain ⟨x,rfl⟩ := (t.e (i+1)).surjective x
    obtain ⟨⟨y,z⟩,rfl⟩ := (u.e (i+1)).surjective y
    let w := ((s.e i).symm (A.d i (s.e (i+1) (x,z)))).1
    have bd : A.d i (s.e (i+1) (x,z)) = s.e i (w,R.d i z) := by
      apply (s.e i).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact Prod.ext rfl (s.proj i x z)
    rw [eq,unshift j,unshift u,bd,← map_neg,Prod.neg_mk,← eq,LinearEquiv.symm_apply_apply]
    simp [Seq.quot,identity]
  let r : Seq F J I := ⟨e,std,incl,proj⟩
  exact ⟨inc r,simpleInclusion r hu,zero⟩

end VertexInclusion

section VertexCoordinates
open ConeSwitch (Suspension)
open private unshift shiftedFiber from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Tubes
open private idZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
variable {Q A R J I U L : Chains G}

/-- The cone map of the strictly commuting cap and quotient square
keeps the whole target component, with no off-diagonal correction. -/
theorem coneUnderCap (π : Map A R) (a : Map U A) (ha : torsion a 0)
    (j : Fiber (comp π a) (Kernel.desuspend J)) (i : Fiber π (Kernel.desuspend I)) :
    ∃ w : Map J I, torsion w 0 ∧
      ∀ n x y, w.app (n+1) (j.e n (x,y)) = i.e n (x,a.app n y) := by
  obtain ⟨w,hw⟩ := shiftExists (fun n => J.V n →ₗ[ℤ[G]] I.V n)
    (fun n => (i.e n).toLinearMap ∘ₗ (LinearMap.id.prodMap (a.app n)) ∘ₗ
      (j.e n).symm.toLinearMap)
  have eq (n : ℤ) x y : w (n+1) (j.e n (x,y)) = i.e n (x,a.app n y) := by
    rw [hw]; simp
  have comm : ∀ n z, I.d n (w (n+1) z) = w n (J.d n z) := by
    apply succAll
    intro n z
    obtain ⟨⟨x,y⟩,rfl⟩ := (j.e (n+1)).surjective z
    rw [eq,unshift i,unshift j,eq,map_neg,a.comm]
    rfl
  let f : Map J I := ⟨w,comm⟩
  obtain ⟨X,⟨r⟩⟩ := ConeSwitch.suspensionExists U
  obtain ⟨Y,⟨s⟩⟩ := ConeSwitch.suspensionExists A
  obtain ⟨b,hb⟩ := r.lift s a
  obtain ⟨p,hp⟩ := r.coneSeq j
  obtain ⟨q,hq⟩ := s.coneSeq i
  refine ⟨f,?_,eq⟩
  rw [← zero_add (0 : Wh G)]
  refine triangular p q (identity R) f b ?_ ?_ (idZero R) (r.simple s a ha b hb)
  · apply succAll
    intro n x
    change w _ _ = _
    simpa only [map_zero,identity,LinearMap.id_apply] using
      (show w (n+1) (p.e (n+1) (x,r.e n 0)) = q.e (n+1) (x,s.e n 0) by
        rw [hp,eq,map_zero,hq])
  · apply succAll
    intro n x y
    obtain ⟨y,rfl⟩ := (r.e n).surjective y
    change ((q.e _).symm (w _ _)).2 = _
    rw [hp,eq,← hq,LinearEquiv.symm_apply_apply,hb]

/-- A comparison to the suspended fibre of the projected target cap
whose image under the cone map is the prescribed inclusion. -/
theorem verticesForCap (s : Seq Q A R) (a : Map U A) (ha : torsion a 0)
    (t : Suspension Q F) (j : Fiber (comp s.quot a) (Kernel.desuspend J))
    (i : Fiber s.quot (Kernel.desuspend I)) :
    ∃ (v : Map F J) (w : Map J I) (b : Map F I),
      torsion v 0 ∧ torsion b 0 ∧ Homotopic (comp w v) b ∧
      (∀ n x y, w.app (n+1) (j.e n (x,y)) = i.e n (x,a.app n y)) ∧
      ∀ n x, b.app (n+1) (t.e n x) = i.e n (0,s.e n (x,0)) := by
  obtain ⟨w,hw,ew⟩ := coneUnderCap s.quot a ha j i
  obtain ⟨b,hb,eb⟩ := vertexInclusion s t i
  obtain ⟨g,hg,hh⟩ := (torsionExistsIff w).mp ⟨_,hw⟩
  refine ⟨comp g b,w,b,?_,hb,?_,ew,eb⟩
  · simpa using chainCompositionProof _ _ _ _ hb (chainInverseProof w g hg hh hw)
  · exact homAround b (identity I) hh

theorem readStalk (hF : Stalk F 1) (b : Map F I) (hb : torsion b 0)
    (x y : F.V (0+1)) (w : I.V (0+1+1))
    (he : b.app (0+1) x = b.app (0+1) y + I.d (0+1) w) : x = y := by
  obtain ⟨g,⟨u,hu⟩,_⟩ := (torsionExistsIff b).mp ⟨_,hb⟩
  have left (z : F.V (0+1)) : g.app (0+1) (b.app (0+1) z) = z := by
    have e := hu 0 z
    simpa only [comp,identity,LinearMap.id_apply,LinearMap.comp_apply,hF.diff,map_zero,
      add_zero] using e.symm
  have e := congrArg (g.app (0+1)) he
  rwa [map_add,← g.comm,hF.diff,add_zero,left,left] at e

end VertexCoordinates

section Residue
open ConeSwitch (Suspension)
open private unshift from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Tubes
variable {Q A R J I U L V : Chains G}

theorem coneCycle {π : Map A R} (i : Fiber π (Kernel.desuspend I))
    (n : ℤ) (x : R.V (n+1)) (y : A.V n)
    (h : I.d n (i.e n (-x,y)) = 0) :
    R.d n x = π.app n y := by
  obtain ⟨k,rfl⟩ : ∃ k : ℤ, n = k+1 := ⟨n-1,by omega⟩
  rw [unshift i,map_neg,← (i.e k).map_zero,(i.e k).injective.eq_iff] at h
  exact (neg_add_eq_zero.mp (congrArg Prod.fst h))

/-- On a cycle the correction is read in Q by lifting the relative
coordinate. Its target cap summand need not vanish. -/
theorem readVertexCycle (s : Seq Q A R) (t : Suspension Q F) (hF : Stalk F 1)
    (i : Fiber s.quot (Kernel.desuspend I))
    (v : Map F J) (w : Map J I) (b : Map F I) (hb : torsion b 0)
    (hv : Homotopic (comp w v) b)
    (eb : ∀ n x, b.app (n+1) (t.e n x) = i.e n (0,s.e n (x,0)))
    (l : Map L F) (z : Map L J) (hl : Homotopic (comp v l) z)
    (y : L.V (0+1)) (hy : L.d 0 y = 0) (a : A.V 0) (x : A.V (0+1))
    (hx : w.app (0+1) (z.app (0+1) y) = i.e 0 (-s.quot.app (0+1) x,a)) :
    l.app (0+1) y = t.e 0 ((s.e 0).symm (a - A.d 0 x)).1 := by
  have cyc := (comp w z).comm 0 y
  simp only [comp,LinearMap.comp_apply,hx,hy,map_zero] at cyc
  have e := readCorrection s i 0 a x (coneCycle i 0 _ _ cyc)
  obtain ⟨h,hh⟩ := hl
  obtain ⟨k,hk⟩ := hv
  have he := congrArg (w.app (0+1)) (hh 0 y)
  have be := hk 0 (l.app (0+1) y)
  simp only [comp,LinearMap.comp_apply,hy,map_zero,add_zero,map_add,← w.comm,hx] at he
  simp only [comp,LinearMap.comp_apply,l.comm,hy,map_zero,add_zero] at be
  refine readStalk hF b hb _ _ (i.e (0+1) (0,-x) - w.app (0+1+1) (h (0+1) y) +
    k (0+1) (l.app (0+1) y)) ?_
  rw [be,eb,map_add,map_sub (I.d (0+1)),eq_sub_of_add_eq he.symm,e]
  abel

end Residue

section Labels
open ConeSwitch (Suspension)
open SmoothPD.Adjoint (sign sign_sq)
variable {Q S : Chains G}

/-- At a stalk any change of vertex order and orientation is simple. -/
theorem orientStalk (h : Stalk F 1) (α β : Fin m ≃ Fin (F.r 1)) (δ : Fin m → ℤ) :
    ∃ f : Map F F, torsion f 0 ∧ ∀ x i, f.app 1 x (β i) = sign (δ i) • x (α i) := by
  have all (n : ℤ) : ∃ (σ : Fin (F.r n) ≃ Fin (F.r n)) (ε : Fin (F.r n) → ℤ),
      ∀ e : n = 1, (e ▸ σ : Fin (F.r 1) ≃ Fin (F.r 1)) = α.symm.trans β ∧
        (e ▸ ε : Fin (F.r 1) → ℤ) = δ ∘ α.symm := by
    by_cases hn : n = 1
    · subst n; exact ⟨_,_,fun _ => ⟨rfl,rfl⟩⟩
    · exact ⟨Equiv.refl _,fun _ => 0,fun e => (hn e).elim⟩
  choose σ ε hσ using all
  let f : Map F F := ⟨fun n => KernelDuality.signed (σ n) (ε n),
    by intro n x; rw [h.diff,h.diff,map_zero]⟩
  refine ⟨f,KernelDuality.signed_simple f (fun n => ⟨σ n,ε n,rfl⟩),?_⟩
  intro x i
  have e : σ 1 = α.symm.trans β := (hσ 1 rfl).1
  have d : ε 1 = δ ∘ α.symm := (hσ 1 rfl).2
  have eq := KernelDuality.signed_app (σ 1) (ε 1) x (α i)
  rw [show σ 1 (α i) = β i by simp [e],show ε 1 (α i) = δ i by simp [d]] at eq
  exact eq

theorem labelVertices (c : Product S k m) (t : Suspension Q F) (h : Stalk F 1)
    (ρ : Fin m ≃ Fin (Q.r 0)) (δ : Fin m → ℤ) :
    ∃ (vertex : Dual (2*(k : ℤ)+1) c.T F) (f : Map F F),
      torsion f 0 ∧ ∀ x y, f.app 1 x = t.e 0 y →
      ∀ i, x (vertex.index (2*k : ℕ) 1 (by omega) (c.topIndex i)) = sign (δ i) • y (ρ i) := by
  obtain ⟨β,hβ⟩ := t.basis 0
  let γ : Fin m ≃ Fin (F.r 1) := ρ.trans β
  have rank (i j : ℤ) (e : i+j=2*(k : ℤ)+1) : c.T.r i = F.r j := by
    by_cases hj : j = 1
    · rw [hj,show i = (↑(2*k : ℕ) : ℤ) by omega]
      exact Fin.equiv_iff_eq.mp ⟨c.topIndex.symm.trans γ⟩
    rw [h j hj,c.top i (by omega)]
  let vertex : Dual (2*(k : ℤ)+1) c.T F := ⟨fun i j e => finCongr (rank i j e),by
    intro i j e x y
    rw [c.top.diff,h.diff]
    simp [evalAt]⟩
  obtain ⟨f,hf,ef⟩ := orientStalk h (c.topIndex.trans (vertex.index _ 1 (by omega))) γ δ
  refine ⟨vertex,f,hf,fun x y he i => ?_⟩
  have ey : t.e 0 y (β (ρ i)) = y (ρ i) := by
    exact (SmoothCapTorsion.row_apply (t.e 0).toLinearMap y (β (ρ i))).trans (by
      rw [Finset.sum_eq_single (ρ i)]
      · have e := congrFun (hβ (ρ i)) (β (ρ i))
        rw [Pi.single_eq_same] at e
        exact (congrArg (y (ρ i) * ·) e).trans (mul_one _)
      · intro j _ hj
        have e := congrFun (hβ j) (β (ρ i))
        rw [Pi.single_eq_of_ne (β.injective.ne hj.symm)] at e
        exact (congrArg (y j * ·) e).trans (mul_zero _)
      · simp)
  have eq := ef x i
  rw [he] at eq
  have ee := congrArg (fun z => sign (δ i) • z) (eq.symm.trans ey)
  rw [smul_smul,sign_sq,one_smul] at ee
  exact ee

end Labels

section ReadSwitch
open private shiftedFiber from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Tubes
open SmoothPD.Adjoint (sign)
variable {B D : Arrow G} {Q A S U V L : Chains G}

/-- Compute every vertex of the simple comparison on mixed cycles.
The lift goes to the target relative to its old boundary. -/
theorem residueSwitch (hk : 2 ≤ k) (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (q : SmoothPDSpec.Dual (2*k+1) B.dst U) (cap : Map V D.src) (hc : torsion cap 0)
    (hd : ∀ i : ℤ, i ≤ k → Subsingleton (homology D.ker i))
    (u : Map U V) (hu : Pull p q B.chain u) (l : CoFiber u L)
    (dual : Dual (2*(k : ℤ)+1) B.ker E) (b : Map L E) (hb : torsion b 0)
    (eb : ∀ x v w, evalAt (dual.index k ((k : ℤ)+1) (by omega)) (B.model.e k (v,w))
      (b.app ((k : ℤ)+1) (l.e k (x,0))) = evalAt (p.index k ((k : ℤ)+1) (by omega)) w x)
    (s : Seq Q A D.dst) (hq : Stalk Q 0) (a : Map U A) (ha : torsion a 0)
    (K : ∀ i, U.V i →ₗ[ℤ[G]] D.dst.V (i+1))
    (hK : ∀ i z, s.quot.app (i+1) (a.app (i+1) z) =
      D.chain.app (i+1) (cap.app (i+1) (u.app (i+1) z)) +
        D.dst.d (i+1) (K (i+1) z) + K i (U.d i z))
    (c : Product S k m) (ρ : Fin m ≃ Fin (Q.r 0)) (δ : Fin m → ℤ) :
    ∃ (F Z : Chains G) (vertex : Dual (2*(k : ℤ)+1) c.T F) (_hF : Stalk F 1)
      (t : Seq D.ker Z F)
      (bd : ∀ i x y, Z.d i (t.e (i+1) (x,y)) = t.e i (D.ker.d i x,0))
      (w : Map E Z) (hw : torsion w 0),
      let sw : Switch c.T B.ker D.ker k := makeSwitch dual vertex t bd w hw
      MiddleCap p cap sw ∧
      ∀ x y, L.d 0 (l.e 0 (x,y)) = 0 →
        ∀ r, s.quot.app (0+1) r = D.chain.app (0+1) (cap.app (0+1) x) + K 0 y →
        ∀ n, sw.lastMap.app 1 (b.app 1 (l.e 0 (x,y)))
            (vertex.index (2*k : ℕ) 1 (by omega) (c.topIndex n)) =
          sign (δ n) • ((s.e 0).symm (a.app 0 y - A.d 0 r)).1 (ρ n) := by
  obtain ⟨F,⟨τ⟩⟩ := ConeSwitch.suspensionExists Q
  have hF : Stalk F 1 := by
    intro i hi
    obtain ⟨d,rfl⟩ : ∃ d : ℤ, i = d+1 := ⟨i-1,by omega⟩
    obtain ⟨σ,_⟩ := τ.basis d
    exact (Fin.equiv_iff_eq.mp ⟨σ.symm⟩).trans (hq d (by omega))
  obtain ⟨vertex,P,hP,eP⟩ := labelVertices c τ hF ρ δ
  obtain ⟨I,⟨i⟩⟩ := shiftedFiber s.quot
  obtain ⟨J,⟨j⟩⟩ := shiftedFiber (comp s.quot a)
  obtain ⟨v,w,d,hv,hd',hv',ew,ed⟩ := verticesForCap s a ha τ j i
  obtain ⟨z,hz⟩ := vertexCorrection (comp D.chain cap) u _ j l K hK
  have hp : torsion (comp v P) 0 := by simpa using chainCompositionProof _ _ _ _ hP hv
  obtain ⟨Z,t,bd,f,hf,mid,track⟩ := switchWithCoordinates hk p q cap hc hd u hu l dual b hb eb
    _ j vertex hF (comp v P) hp K hK z hz
  let sw : Switch c.T B.ker D.ker k := makeSwitch dual vertex t bd f hf
  refine ⟨F,Z,vertex,hF,t,bd,f,hf,mid,fun x y hy r hr => ?_⟩
  apply eP
  refine readVertexCycle s τ hF i v w d hd' hv' ed (comp P (comp sw.lastMap b)) z
    track (l.e 0 (x,y)) hy (a.app 0 y) r ?_
  rw [hz,ew,hr]
  rfl

end ReadSwitch

section Assembly
open SmoothPD.Adjoint (sign sign_sq)
variable {s B R L D : Arrow G} {V U C A Q : Chains G}

/-- A homotopy into the suspended vertices is equality on degree-one cycles. -/
theorem adjointEvaluation (sw : Switch T B.ker D.ker k) (hF : Stalk sw.F 1) (u : Map T B.ker)
    (hu : sw.adjoint u) (y : sw.E.V (0+1)) (hy : sw.E.d 0 y = 0)
    (j : Fin (T.r (2*k : ℕ))) :
    sw.lastMap.app (0+1) y (sw.vertices.index (2*k : ℕ) (0+1) (by omega) j) =
    ev (sw.dual.index (2*k : ℕ) (0+1) (by omega)) y
      (u.app (2*k : ℕ) (Pi.single j 1)) := by
  obtain ⟨f,⟨h,hh⟩,hf⟩ := hu
  have he := hh 0 y
  rw [hy,map_zero,hF.diff,add_zero,add_zero] at he
  have ht := hf (2*k : ℕ) (0+1) (by omega) (Pi.single j 1) y
  rw [he] at ht
  refine Eq.trans ?_ ht
  exact (show _ = Quadratic.bar (evalAt _ (Pi.single j 1) _) by
    simp [evalAt,Pi.single_apply]).trans (barEvaluation _ _ _)

/-- The calculation needed on cellular chains before choosing a switch.
The parameter y is allowed to be nonzero. -/
def ResidueEvaluation (p : SmoothPDSpec.Dual (2*k+1) B.src V) (cap : Map V D.src)
    (π : Seq Q A D.dst) (a : Map U A)
    (u : Map U V) (l : CoFiber u C)
    (K : ∀ i, U.V i →ₗ[ℤ[G]] D.dst.V (i+1))
    (t : Fin m → B.src.V (2*k : ℕ)) (ρ : Fin m ≃ Fin (Q.r 0)) (δ : Fin m → ℤ) : Prop :=
  ∀ x y, C.d 0 (l.e 0 (x,y)) = 0 →
    ∀ z, π.quot.app (0+1) z = D.chain.app (0+1) (cap.app (0+1) x) + K 0 y →
    ∀ i, sign (δ i) • ((π.e 0).symm (a.app 0 y - A.d 0 z)).1 (ρ i) =
      sign ((k : ℤ) - ((k : ℤ)+1)/2) • KernelDuality.ev
        (p.index (2*k : ℕ) 1 (by omega)) x (t i)

/-- Use the same homotopy and marked rows on the cofiber for both vertex
identities and the middle projection. -/
theorem switchFromResidue (hk : 2 ≤ k)
    (q : Diagram s B R) (l : Diagram L R D) (r : Seq s.ker B.ker R.ker)
    (hr : Induced q r) (hd : ∀ i : ℤ, i ≤ k → Subsingleton (homology D.ker i))
    (c : Product s.ker k m) (idx : Fin m ≃ Fin (s.dst.r 0))
    (t : Fin m → s.src.V (2*k : ℕ)) (ht : ∀ i, c.fund i = s.model.e (2*k : ℕ) (0,t i))
    (p : SmoothPDSpec.Dual (2*k+1) B.src V) (cap : Map V D.src) (hc : torsion cap 0)
    (p' : SmoothPDSpec.Dual (2*k+1) B.dst U)
    (π : Seq s.dst A D.dst) (hQ : Stalk s.dst 0) (a : Map U A) (ha : torsion a 0)
    (f : Map B.dst A) (blocks : SeamComparisonsSpec.Blocks q l f π)
    (compute : ∀ (u : Map U V), Pull p p' B.chain u →
      ∀ {C : Chains G} (e : CoFiber u C),
      ∃ (K : ∀ i, U.V i →ₗ[ℤ[G]] D.dst.V (i+1)) (δ : Fin m → ℤ),
        (∀ i z, π.quot.app (i+1) (a.app (i+1) z) =
          D.chain.app (i+1) (cap.app (i+1) (u.app (i+1) z)) +
            D.dst.d (i+1) (K (i+1) z) + K i (U.d i z)) ∧
        ResidueEvaluation (B := B) (D := D) p cap π a u e K
          (fun i => q.src.e (2*k : ℕ) (t i,0)) idx δ) :
    ∃ sw : Switch c.T B.ker D.ker k,
      CapBoundary q l c idx sw p cap ∧ sw.adjoint (comp (inc r) c.inTop) := by
  obtain ⟨u,C,E,e,dual,b,hu,hb,eb,top⟩ := dualCofiber (B := B) p p'
  obtain ⟨K,δ,hK,eval⟩ := compute u hu e
  obtain ⟨F,Z,vertex,hF,split,bd,w,hw,mid,read⟩ :=
    residueSwitch hk p p' cap hc hd u hu e dual b hb eb π hQ a ha K hK c idx δ
  let sw : Switch c.T B.ker D.ker k := makeSwitch dual vertex split bd w hw
  -- The last component is tested on the entire signed cofiber, with arbitrary y.
  have adj : sw.adjoint (comp (inc r) c.inTop) := by
    apply adjointFromModel sw hF _ hd b hb
    intro y hy j
    obtain ⟨n,rfl⟩ := c.topIndex.surjective j
    obtain ⟨⟨x,y⟩,rfl⟩ := (e.e 0).surjective y
    let z := π.e (0+1) (0,D.chain.app (0+1) (cap.app (0+1) x) + K 0 y)
    have hz : π.quot.app (0+1) z = D.chain.app (0+1) (cap.app (0+1) x) + K 0 y := by
      simp [z,Seq.quot]
    rw [fundamentalImage q r hr c n _ (ht n)]
    apply Quadratic.bar.injective
    rw [Quadratic.bar_bar]
    exact (read x y hy z hz n).trans ((eval x y hy z hz n).trans (top x y 0 _ (.inr rfl)).symm)
  refine ⟨sw,⟨mid,δ,?_,?_⟩,adj⟩
  · -- Test the pure cochain on the given lift, before projecting to the vertex.
    intro x hx
    have hc₀ := cofiberPure u e 0 x hx
    refine ⟨b.app (0+1) (e.e 0 (x,0)),⟨?_,?_⟩,?_⟩
    · apply (out_zero E 0 _).mpr
      rw [b.comm,hc₀,map_zero]
    · intro y z
      rw [show (2*(k : ℤ)+1)/2 = k by omega]
      exact (barEvaluation _ _ _).symm.trans (top x 0 y z (.inl rfl))
    · intro z hz i
      have liftEq : π.quot.app (0+1) (f.app (0+1) (B.chain.app (0+1) z)) =
          D.chain.app (0+1) (cap.app (0+1) x) + K 0 0 := by
        rw [blocks.2,map_zero,add_zero]
        exact congrArg (D.chain.app (0+1)) hz
      have h := read x 0 hc₀ _ liftEq i
      rw [map_zero,zero_sub,f.comm,B.chain.comm,← map_neg (f.app 0),
        ← SeamCapDefect.vertexCoordinate blocks] at h
      exact h
  · intro y hy i
    have he := adjointEvaluation sw hF _ adj y hy (c.topIndex i)
    rw [fundamentalImage q r hr c i _ (ht i)] at he
    have hti : c.fund i = s.model.e (2*k) (0,t i) := ht i
    rw [hti,LinearEquiv.symm_apply_apply,Prod.mk_zero_zero,map_zero]
    exact he

end Assembly

set_option maxHeartbeats 6000000 in
/-- Retain the exterior and target readings of the simultaneous comparison
through the lifted cap calculation. Only after the switch has been determined
do we forget the extra target and seam data. -/
theorem proof : SeamVertexResultSpec.statement := by
  intro Y ty cy conn finiteY X ξ k m hk hm A Q z hz sep sk P a v iv hq hi g h hg deg
    J ht hbd T
  let := T.cw
  intro finiteM U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD hq' hl
    r j hr hj tj hd hb c idx geo
  let := subcomplexCWStructure V
  let F := h.comp (inclusion V)
  let I := ContinuousMap.id Y
  obtain ⟨_,_,st,O,K,E,N,hO,hK,hE,hN,u,w₀,y,t,y',cv,ct,M,C,U',T',Z',H,r₀,d,e,j',k',
    f,π,η,dr,dd,de,dj,dk,sub,br,bd',rf,rπ,blocks,rd,rj,rk,sup⟩ :=
    SeamComparisons.comparisons hk hm A Q z hz sep sk P a v iv hq hi g h hg deg J ht hbd
      T finiteM U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD hq' hl
      r j hr hj tj hd hb c idx geo
  let := cv
  let := ct
  obtain ⟨x,y₀,ey,hx,proj⟩ :=
    CutExteriorClass.projected hk hm A Q z sep sk P a v iv hq hi g h hg deg J ht hbd
      T finiteM U S V hu hs hv K N hK hN
  obtain ⟨w,hw⟩ := KernelDuality.liftChain (X := TopCat.of V) (Y := TopCat.of Y) F b x.val
  obtain ⟨Z,⟨p⟩⟩ := SmoothPD.Adjoint.dualExists (2*k+1) B.src
  obtain ⟨cap,hcap,ec⟩ := CutExteriorCap.simple hk hm A Q z hz sep sk P a v iv hq hi
    g h hg deg J ht hbd T finiteM U S V hu hs hv K hK x hx b w hw O hO ω u w₀ M C r₀ d p
  -- Keep the low-degree absolute lift fixed in both computations.
  obtain ⟨L₀,table⟩ := SeamCapDefect.existsTable (W := TopCat.of V) (Y := TopCat.of Y) r₀ w p
  obtain ⟨w',hw'⟩ := KernelDuality.liftChain (X := TopCat.of Y) (Y := TopCat.of Y) I b y₀.val
  obtain ⟨W,⟨p'⟩⟩ := SmoothPD.Adjoint.dualExists (2*k+1) B.dst
  obtain ⟨aY,haY,et⟩ := KernelDuality.Faces.cover_simple (X := TopCat.of Y) (Y := TopCat.of Y)
    A (2*k+1) z I b hz E A (.inl ⟨hE,rfl⟩) ω y t U' T' e j' p' w' y₀ ey hw'
  obtain ⟨t₀,ht₀,defect⟩ := SeamCapDefect.defect hk hm A Q z hz sep sk P a v iv hq hi
    g h hg deg J ht hbd T finiteM U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l
    hS hB hR hL hD hq' hl r j hr hj tj hd hb c idx geo
    O K hO hK x w u w₀ cv M C r₀ d Z p cap hx hw dr dd hcap ec
    ⟨st,E,N,hE,hN,y,t,y',ct,U',T',Z',H,e,j',k',f,π,η,de,dj,dk,sub,br,bd',rf,rπ,
      blocks,rd,rj,rk,sup⟩ L₀ table
  have natural := SeamCapNaturality.naturality hk hm A Q z hz sep sk P a v iv hq hi
    g h hg deg J ht hbd T finiteM U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l
    hS hB hR hL hD hq' hl r j hr hj tj hd hb c idx geo
    O K hO hK x w u w₀ cv M C r₀ d Z p cap hx hw dr dd hcap ec
    st E N hE hN y t y' ct U' T' Z' H e j' k' f π η de dj dk sub br bd' rf rπ
    blocks rd rj rk sup L₀ table y₀ ey proj W p' aY w' hw' haY et
  obtain ⟨sw,boundary,adj⟩ := switchFromResidue hk q l r hr hd c idx t₀ ht₀ p cap hcap
    p' π st aY haY f blocks (by
      -- The actual quotient homotopy determines the lift equation in this cofiber.
      intro pull hp C' co
      obtain ⟨K',hK',lift⟩ := natural pull hp C' co
      obtain ⟨δ',marked⟩ := defect W C' p' pull hp co
      refine ⟨K',δ',hK',?_⟩
      intro X₁ y₁ cycle z₁ liftEq i
      rw [lift X₁ y₁ cycle z₁ liftEq,← SeamCapDefect.vertexCoordinate blocks]
      exact marked X₁ y₁ cycle i)
  exact ⟨sw,⟨O,K,hO,hK,x,w,u,w₀,cv,M,C,r₀,d,Z,p,cap,hx,hw,dr,dd,hcap,ec,boundary⟩,adj⟩

end IndexGeometry.TOP08.SeamVertex
