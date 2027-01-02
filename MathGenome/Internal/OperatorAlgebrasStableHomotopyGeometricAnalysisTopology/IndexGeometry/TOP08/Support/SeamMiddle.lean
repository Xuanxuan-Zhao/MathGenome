import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamMiddleResult
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamSphereCup
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamBoundaryTests
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamBoundarySum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamMiddleAlgebra

noncomputable section
namespace IndexGeometry.TOP08.SeamMiddle
open SimpleMaps KernelSpec Preferred TubeSpec
open SeamTopSpec hiding sign
open KernelDualitySpec hiding Geometric
open SeamMiddleAlgebra (signedAdj evalAdd connecting)
open SmoothPD.Adjoint (sign sign_sq)
open Quadratic (bar bar_mul bar_bar)
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {G : Type} [Group G] {k : ℕ} {U V T A C R : Chains G}
variable {s B R' L D : Arrow G}

section Singular
open KernelDuality.Faces DualCells
open SmoothCapTorsion (row_apply)
variable {Z : Type} [TopologicalSpace Z] {n : ℕ}

lemma capLinear {I : Type} (w : I →₀ ℤ) {a b c : ℕ} (σ : Fin a ≃ Fin b)
    (fronts : I → Fin a → ℤ[G]) (backs : I → Fin c → ℤ[G])
    (cap : (Fin b → ℤ[G]) →ₗ[ℤ[G]] (Fin c → ℤ[G]))
    (hc : ∀ j l, cap (Pi.single (σ j) 1) l =
      w.sum fun x g => g • (bar (fronts x j) * backs x l)) (u : Fin b → ℤ[G]) :
    cap u = w.sum fun x g => g • (bar (evalAt σ (fronts x) u) • backs x) := by
  ext1 l
  rw [row_apply cap u,← Equiv.sum_comp σ]
  simp only [hc,Finsupp.sum,Finset.mul_sum,mul_smul_comm,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,evalAt,map_sum,bar_mul,bar_bar,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

def cochain (p : SmoothPDSpec.Dual n A V) (v : Read Z A) (i j : ℕ)
    (h : i+j=n) (u : V.V j) : Test Z G i :=
  fun x => evalAt (p.index i j (by omega)) (v i x) u

lemma cobRead (v : Read Z A) (hv : Comm v) (i : ℕ)
    (a : A.V i →ₗ[ℤ[G]] ℤ[G]) :
    cob (fun x => a (v i x)) = fun x => a (A.d i (v (i+1) x)) := by
  funext x
  have e : A.d i (v (i+1) x) = ∑ j : Fin (i+2),
      (-1 : ℤ)^j.val • v i (P202Specs.SingularChains.face j x) := by
    ext1 l
    simpa only [component,cob,Finset.sum_apply,Pi.smul_apply] using congrFun (hv i l) x
  rw [e,map_sum]
  simp only [map_zsmul,cob]

lemma cochainClosed (p : SmoothPDSpec.Dual n A V) (v : Read Z A) (hv : Comm v)
    (i j : ℕ) (h : i+(j+1)=n) (u : V.V (j+1)) (hu : V.d j u = 0) :
    cob (cochain p v i (j+1) h u) = 0 := by
  let a : A.V i →ₗ[ℤ[G]] ℤ[G] :=
    { toFun := fun x => evalAt (p.index i (j+1 : ℕ) (by omega)) x u
      map_add' := fun x y => evalAdd _ _ _ _
      map_smul' := by
        intro r x
        simp [evalAt,Finset.mul_sum,mul_assoc] }
  change cob (fun x => a (v i x)) = _
  rw [cobRead v hv]
  funext x
  have e := signedAdj p i j (by omega) (v (i+1) x) u
  rw [hu] at e
  have e' := congrArg (fun t : ℤ[G] => sign ((i : ℤ)+1) • t) e.symm
  simp only [smul_smul,sign_sq,one_smul] at e'
  exact e'.trans (by simp [evalAt])

/-- The front face is evaluated by a cocycle. Thus the only surviving
term on the boundary pairs that cocycle with the coboundary of the test. -/
lemma capStokes (p : SmoothPDSpec.Dual (n+1) A V) (v : Read Z A) (hv : Comm v)
    (r : Read Z C) (i j : ℕ) (h : i+j=n) (w : ZChain Z (n+1))
    (cap : Map V C)
    (hc : ∀ a b, cap.app (j+1 : ℕ) (Pi.single (p.index i (j+1 : ℕ) (by omega) a) 1) b =
      entries w v r i (j+1) (by omega) a b)
    (u : V.V (j+1)) (hu : V.d j u = 0)
    (test : C.V (j+1 : ℕ) →ₗ[ℤ[G]] ℤ[G]) (t : Test Z G j)
    (ht : cob t = fun x => test (r (j+1) x)) :
    (-1 : ℤ)^i • test (cap.app (j+1 : ℕ) u) =
      pair (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of Z) n w)
        h (cochain p v i (j+1) (by omega) u) t := by
  subst n
  rw [← pair_boundary,cochainClosed p v hv i j rfl u hu,ht]
  have zeroPair (s : Test Z G (i+1)) (hs : s = 0) :
      pair w (by omega : i+1+j=i+j+1) s t = 0 := by
    subst s
    simp [pair]
  rw [zeroPair _ rfl,zero_add]
  have val := capLinear w (p.index i (j+1 : ℕ) (by omega))
    (fun x => v i (front (rfl : i+(j+1) = i+j+1) x))
    (fun x => r (j+1) (back (rfl : i+(j+1) = i+j+1) x)) (cap.app (j+1 : ℕ)) hc u
  rw [val]
  simp only [Finsupp.sum,map_sum,map_zsmul,map_smul,smul_eq_mul,pair,cochain]
  rfl
end Singular

section Descend
variable {M : Type} [AddCommGroup M] [Module ℤ[G] M]

def sectionAt (q : Seq A C R) (i : ℤ) : R.V i →ₗ[ℤ[G]] C.V i :=
  (q.e i).toLinearMap ∘ₗ LinearMap.inr _ _ _

lemma descendSeq (q : Seq A C R) (i : ℤ) (f : C.V i →ₗ[ℤ[G]] M)
    (hf : ∀ a, f (q.e i (a,0)) = 0) (x : C.V i) :
    f (sectionAt q i (q.quot.app i x)) = f x := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (q.e i).surjective x
  have e : q.quot.app i (q.e i (a,b)) = b := by simp [Seq.quot]
  rw [e,show (a,b) = (a,0)+(0,b) by simp,map_add,map_add,hf,zero_add]
  rfl

def seamTest (q : Seq A C R) (i : ℤ) (a : A.V i →ₗ[ℤ[G]] M) :
    C.V (i+1) →ₗ[ℤ[G]] M :=
  a ∘ₗ LinearMap.fst _ _ _ ∘ₗ (q.e i).symm.toLinearMap ∘ₗ C.d i

def relativeTest (q : Seq A C R) (l : Seq U R T) (i : ℤ) (a : A.V i →ₗ[ℤ[G]] M) :
    T.V (i+1) →ₗ[ℤ[G]] M :=
  seamTest q i a ∘ₗ sectionAt q (i+1) ∘ₗ sectionAt l (i+1)

/-- Taking the seam coordinates of a boundary descends through both
quotients when the cochain kills boundaries and the old boundary lifts. -/
lemma relativeTest_apply (q : Seq A C R) (l : Seq U R T) (i : ℤ)
    (sep : ∀ u, connecting q i (l.e (i+1) (u,0)) = 0)
    (a : A.V i →ₗ[ℤ[G]] M) (ha : ∀ w, a (A.d i w) = 0) (x : C.V (i+1)) :
    relativeTest q l i a (l.quot.app (i+1) (q.quot.app (i+1) x)) =
      a (((q.e i).symm (C.d i x)).1) := by
  have hq (z) : seamTest q i a (q.e (i+1) (z,0)) = 0 := by
    simp [seamTest,q.inc,ha]
  have hl (u) : (seamTest q i a ∘ₗ sectionAt q (i+1)) (l.e (i+1) (u,0)) = 0 := by
    change a (connecting q i (l.e (i+1) (u,0))) = 0
    rw [sep,map_zero]
  exact (descendSeq l _ _ hl _).trans (descendSeq q _ _ hq x)
end Descend

section Boundary
open KernelDuality.Faces DualCells
variable {Z : Type} [TopologicalSpace Z]

lemma seamStokes (q : Diagram s B R') (l : Diagram L R' D)
    (sep : ∀ u, connecting q.src k (l.src.e ((k : ℤ)+1) (u,0)) = 0)
    (a : s.src.V k →ₗ[ℤ[G]] ℤ[G]) (ha : ∀ w, a (s.src.d k w) = 0)
    (p : SmoothPDSpec.Dual (2*k+1) B.src V)
    (v : Read Z B.src) (hv : Comm v) (r : Read Z D.src)
    (w : ZChain Z (2*k+1)) (cap : Map V D.src)
    (hc : ∀ i j, cap.app (k+1 : ℕ) (Pi.single (p.index k (k+1 : ℕ) (by omega) i) 1) j =
      entries w v r k (k+1) (by omega) i j)
    (u : V.V ((k : ℤ)+1)) (hu : V.d k u = 0)
    (t : Test Z G k) (ht : cob t = fun x => relativeTest q.src l.src k a (r (k+1) x))
    (x : B.src.V ((k : ℤ)+1))
    (hx : l.src.quot.app ((k : ℤ)+1) (q.src.quot.app ((k : ℤ)+1) x) = cap.app ((k : ℤ)+1) u) :
    (-1 : ℤ)^k • a (((q.src.e k).symm (B.src.d k x)).1) =
      SeamBoundarySumSpec.boundaryValue w (cochain p v k (k+1) (by omega) u) t := by
  rw [← relativeTest_apply q.src l.src k sep a ha,hx]
  exact capStokes p v hv r k k (by omega) w cap hc u hu (relativeTest q.src l.src k a) t ht
end Boundary

section OldBoundary
open TubeSpec.Conclusion P202.Cellular P202Specs.Topology
open KTheoryFoundations.RelativeObstructionStages JointTopology.Homotopy
open TubeModels (Book horizontal within)
variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] [CWStructure M]
  [CWStructure Y] {b : Y} {s B R L D : Arrow (Pi1 Y b)}

lemma restrictionDisks {A : Subcomplex M} {F : Subcomplex Y}
    {ω : Orientations} {h : C(M,Y)} {ε : Bases M b L}
    (ha : Restriction ω h A F ε) : ∀ n i z, (ε.1 n i z).1 ∈ A.carrier := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure F
  obtain ⟨f,_,_,_,l,_,cw,_,P,_,e,_,_,_,_,hl,_⟩ := ha
  intro n i z
  rw [hl]
  exact (characteristic A n (e.index n i).val z).property

theorem oldBoundaryLift {A V : Subcomplex M} {F : Subcomplex Y}
    {ω : Orientations} {h : C(M,Y)} {ε : Bases M b L} {δ : Bases M b B}
    (ha : Restriction ω h A F ε) (hv : ExteriorMap ω h V ∅ ∅ δ)
    (sub : A.carrier ⊆ V.carrier) :
    ∃ u : Map L.src B.src, ∀ n : ℕ, ∀ i j, ε.1 n i = δ.1 n j →
      u.app n (Pi.single i 1) = Pi.single j 1 := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure F
  let := subcomplexCWStructure V
  obtain ⟨f,hf,_,_,l,_,cw,_,P,_,e,_,_,_,_,hl,_⟩ := ha
  obtain ⟨O,_,ho,_,_,_,r,_,cw',_,Q,_,d,_,_,_,_,hr,_⟩ := hv
  let := cw
  let := cw'
  let X : Book ω (A.carrier \ ∅) ε.1 :=
    ⟨A,inclusion A,(inclusion F).comp f,_,within A (P202.Topology.emptySubcomplex A) ∅
      (by simp),l,P,e,hl⟩
  let Z : Book ω (V.carrier \ ∅) δ.1 :=
    ⟨V,inclusion V,(ContinuousMap.id Y).comp (h.comp (inclusion V)),_,within V O ∅ ho,r,Q,d,hr⟩
  have inc : Set.range X.i ⊆ Set.range Z.i := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,sub x.property⟩,rfl⟩
  obtain ⟨u,hu⟩ := horizontal X Z h hf (fun _ => rfl) inc
    (fun x _ => ⟨x.property,Set.notMem_empty _⟩)
  exact ⟨u,hu.single⟩

/-- Lifting an old-boundary chain to the exterior commutes with the
differential, so its boundary has zero seam coordinate. -/
theorem separation {A V : Subcomplex M} {F : Subcomplex Y}
    {ω : Orientations} {h : C(M,Y)} {ε : Bases M b L} {δ : Bases M b B}
    {γ : Bases M b s} {ρ : Bases M b R} {σ : Bases M b D}
    {q : Diagram s B R} {l : Diagram L R D}
    (ha : Restriction ω h A F ε) (hv : ExteriorMap ω h V ∅ ∅ δ)
    (sub : A.carrier ⊆ V.carrier) (hq : TubeSpec.Conclusion.Compatible q γ δ ρ)
    (hl : TubeSpec.Conclusion.Compatible l ε ρ σ) (k : ℕ) :
    ∀ u, connecting q.src k (l.src.e ((k : ℤ)+1) (u,0)) = 0 := by
  obtain ⟨f,hf⟩ := oldBoundaryLift ha hv sub
  have eq (n : ℕ) (x : L.src.V n) :
      q.src.e n (0,l.src.e n (x,0)) = f.app n x := by
    have basis (i : Fin (L.src.r n)) :
        q.src.e n (0,l.src.e n (Pi.single i 1,0)) = f.app n (Pi.single i 1) := by
      obtain ⟨j,hj,ej⟩ := (hl.1 n).1 i
      obtain ⟨t,ht,et⟩ := (hq.1 n).2 j
      rw [hj,ht,hf n i t (ej.trans et)]
    let g := sectionAt q.src n ∘ₗ (SeamTopSpec.inc l.src).app n
    have he : g = f.app n := by
      apply LinearMap.ext
      intro y
      have expand : y = ∑ i, y i • (Pi.single i 1 : L.src.V n) := by
        ext1 j
        simp [Pi.single_apply]
      rw [expand,map_sum,map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,basis i |>.symm]; rfl
    exact DFunLike.congr_fun he x
  intro u
  unfold connecting
  erw [eq (k+1) u,f.comm,← eq k,LinearEquiv.symm_apply_apply]
end OldBoundary

section Quotients
open TubeSpec.Conclusion P202.Cellular P202Specs.Topology
open KTheoryFoundations.RelativeObstructionStages JointTopology.Homotopy
open TubeModels (Book Push horizontal within)
variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] [CWStructure M]
  {b : Y} {s B R L D : Arrow (Pi1 Y b)}

lemma byColumns {a c : ℕ} (f g : (Fin a → ℤ[G]) →ₗ[ℤ[G]] (Fin c → ℤ[G]))
    (eq : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) (x) : f x = g x := by
  have h : x = ∑ i, x i • (Pi.single i 1 : Fin a → ℤ[G]) := by
    ext1 j
    simp [Pi.single_apply]
  rw [h,map_sum,map_sum]
  simp only [map_smul,eq]

lemma doubleQuotient {S T : Set M} {ω : Orientations}
    {γ : Bases M b s} {ε : Bases M b L} {δ : Bases M b B}
    {ρ : Bases M b R} {σ : Bases M b D}
    {q : Diagram s B R} {l : Diagram L R D}
    (hq : TubeSpec.Conclusion.Compatible q γ δ ρ)
    (hl : TubeSpec.Conclusion.Compatible l ε ρ σ)
    (X : Book ω S δ.1) (Z : Book ω T σ.1)
    (offS : ∀ n i z, (γ.1 n i z).1 ∉ T)
    (offA : ∀ n i z, (ε.1 n i z).1 ∉ T)
    (f : Map B.src D.src) (hf : Push X Z id f) (n : ℕ) (x : B.src.V n) :
    f.app n x = l.src.quot.app n (q.src.quot.app n x) := by
  have hs (u) : f.app n (q.src.e n (u,0)) = 0 := by
    apply byColumns (f.app n ∘ₗ (inc q.src).app n) 0 _ u
    intro i
    obtain ⟨j,hj,ej⟩ := (hq.1 n).1 i
    change f.app n (q.src.e n (Pi.single i 1,0)) = 0
    rw [hj]
    exact hf.kill n j (fun z => by rw [← ej]; exact offS n i z)
  let g := f.app n ∘ₗ sectionAt q.src n
  have ha (u) : g (l.src.e n (u,0)) = 0 := by
    apply byColumns (g ∘ₗ (inc l.src).app n) 0 _ u
    intro i
    obtain ⟨j,hj,ej⟩ := (hl.1 n).1 i
    obtain ⟨t,ht,et⟩ := (hq.1 n).2 j
    change f.app n (q.src.e n (0,l.src.e n (Pi.single i 1,0))) = 0
    rw [hj,ht]
    exact hf.kill n t (fun z => by rw [← et,← ej]; exact offA n i z)
  have hd (u) : g (sectionAt l.src n u) = u := by
    apply byColumns (g ∘ₗ sectionAt l.src n) LinearMap.id _ u
    intro i
    obtain ⟨j,hj,ej⟩ := (hl.1 n).2 i
    obtain ⟨t,ht,et⟩ := (hq.1 n).2 j
    change f.app n (q.src.e n (0,l.src.e n (0,Pi.single i 1))) = Pi.single i 1
    rw [hj,ht]
    exact hf.single n t i (ej.trans et).symm
  exact (descendSeq q.src n _ hs x).symm.trans
    ((descendSeq l.src n _ ha _).symm.trans (hd _))

open DeckSpec SimpleMaps.Transport
/-- Both quotients together are induced by the identity on the cover,
viewed as a map from the absolute pair to the full boundary pair. -/
theorem realizeQuotient {V S A : Subcomplex M}
    {ω : Orientations} {h : C(M,Y)}
    {γ : Bases M b s} {ε : Bases M b L} {δ : Bases M b B}
    {ρ : Bases M b R} {σ : Bases M b D}
    {q : Diagram s B R} {l : Diagram L R D}
    (hq : TubeSpec.Conclusion.Compatible q γ δ ρ)
    (hl : TubeSpec.Conclusion.Compatible l ε ρ σ)
    (hS : ∀ n i z, (γ.1 n i z).1 ∈ S.carrier)
    (hA : ∀ n i z, (ε.1 n i z).1 ∈ A.carrier) :
    letI := subcomplexCWStructure V
    let p := h.comp (inclusion V)
    ∀ (O K : Subcomplex V), O.carrier = ∅ →
    K.carrier = (inclusion V) ⁻¹' (S.carrier ∪ A.carrier) →
    ∀ {u : Choices p b O} {v : Choices p b K} [CWStructure (DeckSpec.Space p b)]
      {P : Frame p b O ω u} {Q : Frame p b K ω v}
      (e : Enumeration P B.src) (d : Enumeration Q D.src),
      (∀ i j z, δ.1 i j z = ((characteristic V i (e.index i j).val z).val,
        ((u i (e.index i j)).val z).val.2)) →
      (∀ i j z, σ.1 i j z = ((characteristic V i (d.index i j).val z).val,
        ((v i (d.index i j)).val z).val.2)) →
      ∃ (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space p b))
        (hF : Set.MapsTo F.map P.B.carrier Q.B.carrier),
        (∀ x, F.map x = x) ∧ Realizes e d (comp l.src.quot q.src.quot) F hF := by
  let := subcomplexCWStructure V
  intro p O K ho hk u v cp P Q e d he hd
  let X : Book ω (V.carrier \ ∅) δ.1 :=
    ⟨V,inclusion V,p,O,within V O ∅ (by simpa using ho),u,P,e,he⟩
  let Z : Book ω (V.carrier \ (S.carrier ∪ A.carrier)) σ.1 :=
    ⟨V,inclusion V,p,K,within V K _ hk,v,Q,d,hd⟩
  obtain ⟨f,hf⟩ := horizontal X Z h (fun _ => rfl) (fun _ => rfl)
    (fun _ hx => hx) (fun x hx => ⟨hx.1,Set.notMem_empty _⟩)
  have eq := doubleQuotient hq hl X Z
    (fun i j z hz => hz.2 (Or.inl (hS i j z)))
    (fun i j z hz => hz.2 (Or.inr (hA i j z))) f hf
  obtain ⟨F,hF,hid,hf⟩ := hf
  refine ⟨F,hF,fun x => ?_,fun i x => ?_⟩
  · apply Subtype.ext
    have e := hid x
    have es := congrArg Prod.snd e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) es
  · exact (eq i _).symm.trans (hf i x)
end Quotients

section OnBoundary
open LocalSpec P202.Cellular
open KernelDuality.Faces DualCells DeckSpec P202Specs.Topology
open SmoothPDSpec (push)
open P202Specs.SingularChains (boundary)
variable {X Y : TopCat.{0}} {f : C(X,Y)} {b : Y} {O K : Set X}
  {A C R U T V : Chains (Pi1 Y b)}

lemma goodLinear {n d : ℕ}
    (x : S (DeckSpec.Space f b) n → Fin d → ℤ[Pi1 Y b])
    (hx : ∀ i, Good (X := X) (Y := Y) O (component x i))
    (a : (Fin d → ℤ[Pi1 Y b]) →ₗ[ℤ[Pi1 Y b]] ℤ[Pi1 Y b]) :
    Good (X := X) (Y := Y) O (fun s => a (x s)) := by
  constructor
  · intro s hs
    change a (x s) = 0
    rw [show x s = 0 from funext fun i => (hx i).1 s hs,map_zero]
  · intro s t g h
    have eq : x t = unitG b g • x s := funext fun i => (hx i).2 s t g h
    change a (x t) = unitG b g * a (x s)
    rw [eq,map_smul,smul_eq_mul]

lemma goodCochain {n i j : ℕ} (p : SmoothPDSpec.Dual n C V)
    (v : Read (DeckSpec.Space f b) C)
    (hv : ∀ l, Good (X := X) (Y := Y) O (component (v i) l))
    (e : i+j=n) (u : V.V j) :
    Good (X := X) (Y := Y) O (cochain p v i j e u) := by
  exact goodLinear (X := X) (Y := Y) (v i) hv
    { toFun := fun x => evalAt (p.index i j (by omega)) x u
      map_add' := fun x y => evalAdd _ _ _ _
      map_smul' := by intro r x; simp [evalAt,Finset.mul_sum,mul_assoc] }

end OnBoundary

section Assembly
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec.Conclusion
open P202.Cellular DeckSpec JointTopology.Homotopy P202Specs.Topology
open KTheoryFoundations.EquivariantPrismChainsSpec HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages
open KernelDuality.Faces DualCells

set_option maxHeartbeats 4000000 in
theorem statement : SeamMiddleResultSpec.statement := by
  intro Y ty cy conn fin X ξ k m hk hm A Q z hz sep sk P a v iv hq hi g h hg deg J ht hbd T
  let := T.cw
  intro fm U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD cq cl
    r j hr hj sj hd hb c idx sw geom data adj
  let cv := subcomplexCWStructure V
  let F := h.comp (inclusion V)
  -- Fix the same lifted chain and the same two cellular readings throughout.
  have data' := data
  obtain ⟨O,K,hO,hK,x,w,u,v',cw,M,C,r0,e,Z,p,cap,hx,hw,hδ,hσ,tc,mat,cb⟩ := data'
  let := cw
  refine SeamMiddleAlgebra.finish hk hm A Q z hz sep sk P a v iv hq hi g h hg deg J ht hbd T
    fm U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD cq cl
    r j hr hj sj hd hb c idx sw geom data adj Z p cap cb ?_
  dsimp only
  intro f hf inv
  obtain ⟨_,_,_,_,_,old,_,_⟩ := Tubes.pieces a (P.dim.trans (by omega)) (by omega) hi
  have av : T.sub.carrier ⊆ V.carrier := by rw [T.carrier,hv]; exact old
  have separate := separation hL hB av cq cl k
  have quot := realizeQuotient (V := V) (h := h) cq cl (restrictionDisks hS)
    (restrictionDisks hL) O K hO hK r0 e hδ hσ
  obtain ⟨lift,o,gm,gl,t,hlift,hgen,tests,axes⟩ :=
    SeamBoundaryTests.restriction hk hm A Q z hz sep sk P a v iv hq hi g h hg deg J ht hbd T
      fm U S V hu hs hv b ω s B R L D γ δ ρ ε σ q l hS hB hR hL hD cq cl
      r j hr hj sj hd hb c idx sw geom data adj O K hO hK x w u v' cw M C r0 e Z p cap
      hx hw hδ hσ tc mat cb quot separate f hf inv
  let absRead := read (X := TopCat.of V) (Y := TopCat.of Y) r0
  let relRead := read (X := TopCat.of V) (Y := TopCat.of Y) e
  have hcomm := read_comm (X := TopCat.of V) (Y := TopCat.of Y) r0
  let row := fun j : Fin (m+m) => LinearMap.proj j ∘ₗ f
  have rowzero (j) (w) : row j (s.src.d k w) = 0 := congrFun (hf w) j
  have dt (j) : cob (t j) = fun s' => relativeTest q.src l.src k (row j) (relRead (k+1) s') :=
    funext (tests j).2.1
  have good (j) : Good (X := TopCat.of V) (Y := TopCat.of Y) K.carrier (cob (t j)) := by
    rw [dt]
    exact goodLinear (X := TopCat.of V) (Y := TopCat.of Y) (relRead (k+1))
      (read_good (X := TopCat.of V) (Y := TopCat.of Y) e (k+1)) _
  -- The component orientations are chosen before the dual cycle and lift.
  obtain ⟨d,hEval⟩ := SeamBoundarySum.evaluate (Y := Y) hk hm P a hi T fm U S V hu hs hv
    K hK x hx b F w hw lift o gm gl hlift hgen t
    (fun j => ⟨(tests j).1,(good j).2,(good j).1,(tests j).2.2⟩)
  refine ⟨d,?_⟩
  intro y hy z' _ hz' i
  let A' := cochain p absRead k (k+1) (by omega) y
  have gA := goodCochain (X := TopCat.of V) (Y := TopCat.of Y) p absRead
    (read_good (X := TopCat.of V) (Y := TopCat.of Y) r0 k) (by omega : k+(k+1)=2*k+1) y
  have hA := cochainClosed p absRead hcomm k k (by omega) y hy
  let value := fun a : Fin (m+m) => evalAt (p.index k ((k : ℤ)+1) (by omega))
    (q.src.e k (((s.model.e k).symm (c.middle (Pi.single a 1))).2,0)) y
  obtain ⟨e1,e2⟩ := hEval A' gA.2 hA value (axes y hy) i
  have eq (j : Fin (m+m)) :
      (-1 : ℤ)^k • f (((q.src.e k).symm (B.src.d k z')).1) j =
        SeamBoundarySumSpec.boundaryValue w A' (t j) :=
    seamStokes q l separate (row j) (rowzero j) p absRead hcomm relRead w cap
      (mat k (k+1) (by omega)) y hy (t j) (dt j) z' hz'
  -- Reversing the two sphere factors contributes a second parity sign.
  constructor
  · have ee := (eq (Fin.natAdd m i)).trans e1
    rw [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at ee
    exact ee
  · have ee := congrArg (fun a : ℤ[Pi1 Y b] => (-1 : ℤ)^k • a) ((eq (Fin.castAdd m i)).trans e2)
    rw [smul_smul,smul_smul,← SmoothPD.Adjoint.sign_nat,sign_sq,one_smul,one_smul] at ee
    exact ee

end Assembly
end IndexGeometry.TOP08.SeamMiddle
