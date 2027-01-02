import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamCapDefect
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ConeSwitch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamBoundaryClasses

noncomputable section
namespace IndexGeometry.TOP08.SeamCapDefect
open DeckSpec hiding component
open SimpleMaps DualCells KernelDualitySpec SeamCapDefectSpec KernelDuality.Faces
open P202.Cellular P202Specs.Topology TubeSpec.Conclusion
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {W Y : TopCat.{0}} [CWStructure W] [CWStructure Y]
    {b : Y} {F : C(W,Y)} {O : Subcomplex W} {ω : Orientations} {u : Choices F b O}
    [CWStructure (DeckSpec.Space F b)] {M : Frame F b O ω u}
    {B Z : Chains (Pi1 Y b)} {n : ℕ} (r : Enumeration M B)
    (w : ZChain (DeckSpec.Space F b) n) (p : SmoothPDSpec.Dual n B Z)

theorem existsTable :
    ∃ L₀, AbsoluteTable (W := W) (Y := Y) r w p L₀ := by
  let R := KernelDuality.Faces.read (X := W) (Y := Y) r
  let a := entries w R R
  have make (j : ℤ) : ∃ L : Z.V j →ₗ[ℤ[Pi1 Y b]] B.V j,
      ∀ i q : ℕ, ∀ (e : i+q=n) (h : j=q) t l,
        L (Pi.single (p.index i j (by omega) t) 1) (Fin.cast (congrArg B.r h.symm) l) =
          a i q e t l := by
    by_cases ok : ∃ i q : ℕ, i+q=n ∧ j=q
    · obtain ⟨i,q,e,rfl⟩ := ok
      let A := p.index i q (by omega)
      obtain ⟨L,hL⟩ := SmoothPD.Adjoint.byEntries (fun t l => a i q e (A.symm t) l)
      refine ⟨L,?_⟩
      intro i' q' e' h t l
      obtain rfl : q' = q := by omega
      obtain rfl : i' = i := by omega
      change L (Pi.single (A t) 1) l = _
      rw [hL,A.symm_apply_apply]
    · exact ⟨0,fun i q e h => (ok ⟨i,q,e,h⟩).elim⟩
  choose L hL using make
  exact ⟨L,fun i j _ e t l => hL j i j e rfl t l⟩

open SmoothCapTorsion (row_apply)

/-- A comparison inverse constant on points makes the absolute cap
differential defect vanish on every closed degree-one input. -/
theorem constantDefect {d : ℕ} (w : ZChain (DeckSpec.Space F b) (d+1))
    (p : SmoothPDSpec.Dual (d+1) B Z)
    {L : ∀ j : ℤ, Z.V j →ₗ[ℤ[Pi1 Y b]] B.V j}
    (tab : AbsoluteTable (W := W) (Y := Y) r w p L)
    (constant : ∀ s t, readFace (X := W) (Y := Y) r 0 s = readFace (X := W) (Y := Y) r 0 t)
    (x : Z.V 1) (hx : Z.d 0 x = 0) :
    L 0 (Z.d 0 x) - B.d 0 (L 1 x) = 0 := by
  let R := KernelDuality.Faces.read (X := W) (Y := Y) r
  have hz (l : Fin (B.r 0)) : component (fun s => B.d 0 (R 1 s)) l = 0 := by
    have hc := read_comm (X := W) (Y := Y) r 0 l
    rw [show component (fun s => B.d 0 (R 1 s)) l = cob (component (R 0) l) from hc]
    funext s
    change (∑ i : Fin 2, (-1 : ℤ)^i.val • R 0 (P202Specs.SingularChains.face i s) l) = 0
    rw [Fin.sum_univ_two,show R 0 (P202Specs.SingularChains.face 0 s) = R 0 (P202Specs.SingularChains.face 1 s) from constant _ _]
    simp
  have hb (t : Fin (B.r d)) (l : Fin (B.r 0)) :
      B.d 0 (L 1 (Pi.single (p.index d 1 (by omega) t) 1)) l = 0 := by
    rw [row_apply (B.d 0)]
    have eq := pair_d_right (D := B) w (show d+1=d+1 from rfl) 0
      (component (R d) t) (R 1) l
    rw [hz] at eq
    have zero : pair w (show d+1=d+1 from rfl) (component (R d) t) (0 : Test _ _ 1) = 0 := by simp [pair,Finsupp.sum]
    rw [← zero,eq]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a => a * B.d 0 (Pi.single j 1) l) (tab d 1 (by decide) rfl t j)
  rw [hx,map_zero,zero_sub,neg_eq_zero]
  funext l
  change (B.d 0 ∘ₗ L 1) x l = 0
  rw [row_apply (B.d 0 ∘ₗ L 1) x]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨t,rfl⟩ := (p.index d 1 (by omega)).surjective j
  rw [LinearMap.comp_apply]
  exact (congrArg (fun a => x (p.index d 1 (by omega) t) * a) (hb t l)).trans (mul_zero _)


open CategoryTheory JointTopology.CellComparison

/-- With trivial deck group the inverse of a comparison can be replaced
by any homotopic map without affecting its filtered forward map. -/
theorem changeInverse {A : Subcomplex W} {G : Type} [Group G] [Subsingleton G]
    {a : Action G A} (c : Comparison a) (f : Sing A ⟶ CCell A)
    (h : Homotopy c.e.inv f) :
    ∃ c' : Comparison a, c'.e.hom = c.e.hom ∧ c'.e.inv = f := by
  have hc (g : G) (i : ℕ) : leftC a g i = 𝟙 _ := by
    obtain rfl : g = 1 := Subsingleton.elim _ _
    unfold leftC layerPush
    rw [show JointTopology.CellChains.onLayer A A (a.act 1) (a.stable 1) i = 𝟙 _ by
      apply P202Specs.RelativeSingularChains.PairMap.ext
      ext x
      exact Subtype.ext (a.one x.val)]
    exact CategoryTheory.Functor.map_id _ _
  have hs (g : G) : leftS a g = 𝟙 _ := by
    obtain rfl : g = 1 := Subsingleton.elim _ _
    unfold leftS push
    rw [show JointTopology.CellChains.onTotal A A (a.act 1) (a.stable 1) = 𝟙 _ by
      apply P202Specs.RelativeSingularChains.PairMap.ext
      ext x
      exact a.one _]
    exact CategoryTheory.Functor.map_id _ _
  refine ⟨⟨(c.e.symm.copy h).symm,c.filtered,c.forward,?_,?_,?_⟩,rfl,rfl⟩
  · intro g i
    simp [hs,hc]
    rfl
  · intro g i j
    simp [hc]
    rfl
  · intro g i j
    simp [hs]
    rfl

theorem absoluteTable : SeamCapDefectSpec.existsAbsoluteTable := by
  unfold SeamCapDefectSpec.existsAbsoluteTable
  intro Y _ _ _ _ X ξ k m hk hm A Q z hz hd hs P a v hv hQ ha g h hg hp J hJ hb T hf U S V hu hS hV b ω s B R L D γ δ ρ ε σ q l _ _ _ _ _ _ _ r j _ _ _ _ _ c idx hc
  intro n F O K _ _ x w u v₀ cw M C r₀ d Z p cap _ _ _ _ _ _
  letI := T.cw
  letI := KTheoryFoundations.RelativeObstructionStages.subcomplexCWStructure V
  letI := cw
  exact existsTable (W := TopCat.of V) (Y := TopCat.of Y) r₀ w p

open Preferred KernelSpec TubeSpec
theorem mixedBoundary {G : Type} [Group G] {s B R : TubeSpec.Arrow G}
    (q : Diagram s B R) (hs : Stalk s.dst 0)
    {d : ℕ} {Z U C : Chains G}
    (p : SmoothPDSpec.Dual (d+1) B.src Z)
    (p' : SmoothPDSpec.Dual (d+1) B.dst U)
    {u : SimpleMaps.Map U Z} (hu : Pull p p' B.chain u)
    (e : CoFiber u C) (X : Z.V 1) (y : U.V 0)
    (hx : C.d 0 (e.e 0 (X,y)) = 0) (a : s.src.V ((d : ℤ)+1)) :
    KernelDuality.ev (p.index d 1 (by omega)) X (q.src.e d (s.src.d d a,0)) = 0 := by
  have he : Z.d 0 X = u.app 0 y := by
    erw [e.bd (-1)] at hx
    have hz : e.e (-1) (0,0) = 0 := (e.e (-1)).map_zero
    exact sub_eq_zero.mp (congrArg Prod.fst ((e.e (-1)).injective (hx.trans hz.symm)))
  have hp := KernelDuality.ev_natural (p'.index (d+1) 0 (by omega))
    (p.index (d+1) 0 (by omega)) (B.chain.app (d+1)) (u.app 0) 1
    (by simpa using hu (d+1) 0 (by omega)) y (q.src.e (d+1) (a,0))
  have hv := KernelDuality.ev_d p d 0 (by omega) X (q.src.e (d+1) (a,0))
  have hz : s.chain.app (d+1) a = 0 := by
    funext i
    have hi := i.isLt
    have := hs ((d : ℤ)+1) (by omega)
    omega
  rw [he,hp,q.left,hz,show ((0,0) : s.dst.V ((d : ℤ)+1) × R.dst.V ((d : ℤ)+1)) = 0 from rfl,
    map_zero,q.src.inc] at hv
  have hh := congrArg (fun z => SmoothPD.Adjoint.sign ((d : ℤ)+1) • z) hv.symm
  rw [smul_smul,SmoothPD.Adjoint.sign_sq,one_smul] at hh
  simpa [KernelDuality.ev] using hh

open SmoothPD.Adjoint (sign sign_nat)

theorem basisDefect {d : ℕ} (w : ZChain (DeckSpec.Space F b) (d+1))
    (p : SmoothPDSpec.Dual (d+1) B Z)
    {L : ∀ j : ℤ, Z.V j →ₗ[ℤ[Pi1 Y b]] B.V j}
    (tab : AbsoluteTable (W := W) (Y := Y) r w p L)
    (t : Fin (B.r d)) (l : Fin (B.r 0)) :
    let R := KernelDuality.Faces.read (X := W) (Y := Y) r
    let X := Pi.single (p.index d 1 (by omega) t) (1 : ℤ[Pi1 Y b])
    (L 0 (Z.d 0 X) - B.d 0 (L 1 X)) l =
      (-1 : ℤ)^(d+1) • pair (P202Specs.SingularChains.boundary ℤ ℤ
        (TopCat.of (DeckSpec.Space F b)) d w) (Nat.add_zero d)
        (component (R d) t) (component (R 0) l) := by
  intro R X
  have hb := pair_boundary w (component (R d) t) (component (R 0) l)
  have hc : Comm R := read_comm (X := W) (Y := Y) r
  rw [← hc d t, ← hc 0 l, pair_d_left (C := B),pair_d_right (D := B)] at hb
  have hd : (-1 : ℤ)^(d+1) * (-1 : ℤ)^d = -1 := by
    rw [← pow_add,show d+1+d=2*d+1 by omega,pow_succ,pow_mul]
    norm_num
  erw [← hb,smul_add,smul_smul,hd,neg_one_smul,← sub_eq_add_neg,Pi.sub_apply]
  congr 1
  · rw [row_apply,← Equiv.sum_comp (p.index (d+1 : ℕ) 0 (by omega)),Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [X]
    erw [p.diff d 0 (by omega),tab (d+1) 0 (by decide) (by omega),smul_mul_assoc]
    have hs := sign_nat (d+1)
    rw [Nat.cast_add,Nat.cast_one] at hs
    rw [← hs]
    rfl
  · rw [row_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a => a * B.d 0 (Pi.single j 1) l) (tab d 1 (by decide) rfl t j)
section Points
open SeamComparisonsSpec IndexGeometry.GEO12
variable {Y : Type} [TopologicalSpace Y] [CWStructure Y] {b : Y}
    {M : Manifold} [CWStructure M] {m : ℕ}
    {s B R L D : TubeSpec.Arrow (Pi1 Y b)}
    {S V old : Subcomplex M} {A Q : Subcomplex Y} {h : C(M,Y)}
    {q : Diagram s B R} {l : Diagram L R D} {γ : Bases M b s}
    {v : Fin m → Y} {idx : Fin m ≃ Fin (s.dst.r 0)}
    {rS : Reading (DeckSpec.Space (h.comp (inclusion S)) b) s.src}
    {rV : Reading (DeckSpec.Space (h.comp (inclusion V)) b) B.src}
    {rY : Reading (IdSpace b) B.dst}

theorem pointRead (hs : Support S V old A Q h q l γ v idx rS rV rY) (i : Fin m) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
    ∀ (w : IdSpace b), (∀ t, γ.2 0 (idx i) t = w.val) → w.val.1 = v i →
      ∀ g (x : DualCells.S (DeckSpec.Space (h.comp (inclusion V)) b) 0), (∀ t, (DualCells.eval x t).val.1.val ∈ S.carrier) →
        (∀ t, DualCells.eval (post (lift (h.comp (inclusion V))) x) t = DeckSpec.move g w) →
        B.chain.app 0 (rV 0 x) = LocalSpec.unitG b g • q.dst.e 0 (e • Pi.single (idx i) 1,0) := by
  obtain ⟨_,_,_,_,hv,N,hN,hzero,_⟩ := hs
  obtain ⟨e,he,hr⟩ := hv i
  refine ⟨e,he,?_⟩
  intro w hw hw' g x hx hg
  have ht := hN.2.1 x
  rw [hzero 0 x hx,map_zero,sub_eq_zero] at ht
  exact ht.trans (hr w hw hw' g _ hg)

theorem oldRead (hs : Support S V old A Q h q l γ v idx rS rV rY)
    {H : Chains (Pi1 Y b)} {f : SimpleMaps.Map B.dst H} {π : Seq s.dst H D.dst}
    (hf : Blocks q l f π)
    (ha : ∀ x, x ∈ old.carrier → h x ∈ A.carrier)
    (x : DualCells.S (DeckSpec.Space (h.comp (inclusion V)) b) 0)
    (hx : ∀ t, (DualCells.eval x t).val.1.val ∈ old.carrier) :
    f.app 0 (B.chain.app 0 (rV 0 x)) = 0 := by
  obtain ⟨_,_,hA,_,_,N,hN,_,ho⟩ := hs
  obtain ⟨a,he⟩ := ho 0 x hx
  obtain ⟨c,hc⟩ := hA 0 (post (lift (h.comp (inclusion V))) x) (fun t => ha _ (hx t))
  have ht := hN.2.1 x
  have ht' := congrArg (f.app 0) ht
  change f.app 0 (B.chain.app 0 (rV 0 x) - rY 0 _) = f.app 0 (B.dst.d 0 (N 0 x)) at ht'
  erw [map_sub,hc,hf.1,← f.comm,he,hf.1] at ht'
  have hz (i : ℤ) : π.e i (0,0) = 0 := (π.e i).map_zero
  simpa only [hz,map_zero,sub_zero] using ht'

end Points

lemma pairRight {T : Type} [TopologicalSpace T] {G : Type} [Group G] {d a c : ℕ}
    (z : ZChain T d) (u : Test T G d) (v : DualCells.S T 0 → Fin c → ℤ[G])
    (f : (Fin c → ℤ[G]) →ₗ[ℤ[G]] (Fin a → ℤ[G])) (i : Fin a) :
    pair z (Nat.add_zero d) u (fun x => f (v x) i) =
    ∑ j, pair z (Nat.add_zero d) u (component v j) * f (Pi.single j 1) i := by
  simp only [pair,Finsupp.sum,component,row_apply f (v _),Finset.mul_sum,
    Finset.smul_sum,Finset.sum_mul,smul_mul_assoc,mul_assoc]
  rw [Finset.sum_comm]

theorem linearDefect {d : ℕ} (w : ZChain (DeckSpec.Space F b) (d+1))
    (p : SmoothPDSpec.Dual (d+1) B Z)
    {L : ∀ j : ℤ, Z.V j →ₗ[ℤ[Pi1 Y b]] B.V j}
    (tab : AbsoluteTable (W := W) (Y := Y) r w p L)
    {a : ℕ} (f : B.V 0 →ₗ[ℤ[Pi1 Y b]] (Fin a → ℤ[Pi1 Y b])) (i : Fin a)
    (X : Z.V 1) :
    let R := KernelDuality.Faces.read (X := W) (Y := Y) r
    f (L 0 (Z.d 0 X) - B.d 0 (L 1 X)) i =
      ∑ t, X (p.index d 1 (by omega) t) *
        ((-1 : ℤ)^(d+1) • pair (P202Specs.SingularChains.boundary ℤ ℤ
          (TopCat.of (DeckSpec.Space F b)) d w) (Nat.add_zero d)
          (component (R d) t) (fun x => f (R 0 x) i)) := by
  intro R
  let A₀ : Z.V 1 →ₗ[ℤ[Pi1 Y b]] B.V 0 := L 0 ∘ₗ Z.d 0
  let A₁ : Z.V 1 →ₗ[ℤ[Pi1 Y b]] B.V 0 := B.d 0 ∘ₗ L 1
  let A := f ∘ₗ (A₀ - A₁)
  change A X i = _
  rw [row_apply,← Equiv.sum_comp (p.index d 1 (by omega))]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  dsimp only [A,A₀,A₁,LinearMap.comp_apply,LinearMap.sub_apply]
  rw [row_apply f]
  erw [pairRight _ _ (R 0) f i,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← smul_mul_assoc]
  exact congrArg (fun x => x * f (Pi.single j 1) i) (basisDefect r w p tab t j)

theorem pushedGood {a : ℕ} (f : B.V 0 →ₗ[ℤ[Pi1 Y b]] (Fin a → ℤ[Pi1 Y b])) (i : Fin a)
    (A : Set W) (hz : ∀ x, (∀ t, (DualCells.eval x t).val.1 ∈ A) →
      f (readFace (X := W) (Y := Y) r 0 x) = 0) :
    Good (X := W) (Y := Y) (f := F) (b := b) (p := 0) A
      (fun x => f (readFace (X := W) (Y := Y) r 0 x) i) := by
  refine ⟨fun x h => congrFun (hz x h) i,?_⟩
  intro x y g h
  have eq : readFace (X := W) (Y := Y) r 0 y = LocalSpec.unitG b g •
      readFace (X := W) (Y := Y) r 0 x := by
    funext j
    exact (read_good (X := W) (Y := Y) r 0 j).2 x y g h
  dsimp only
  rw [eq,map_smul]
  rfl


open SmoothPDSpec (push)
theorem descendSum [ConnectedSpace Y] {d m : ℕ} {A : Set W}
    {v : Test (DeckSpec.Space F b) (Pi1 Y b) 0}
    (hv : Good (X := W) (Y := Y) (f := F) (b := b) A v)
    (t : Fin (B.r d)) (w : ZChain (DeckSpec.Space F b) d)
    (z : Fin m → ZChain (DeckSpec.Space F b) d) (old : ZChain W d)
    (ho : ∀ s, ¬ PDSpec.inside A s → old s = 0)
    (hw : (show ZChain W d from push (down (X := W) (Y := Y) F b) d w) =
      old + ∑ i, (show ZChain W d from push (down (X := W) (Y := Y) F b) d (z i))) :
    let u := component (KernelDuality.Faces.read (X := W) (Y := Y) r d) t
    pair w (Nat.add_zero d) u v = ∑ i, pair (z i) (Nat.add_zero d) u v := by
  intro u
  have h := descend (read_good (X := W) (Y := Y) r d t) hv (Or.inr (Set.Subset.refl A))
    (Nat.add_zero d) (w - ∑ i, z i) (by
      apply (CapSection.Reversed.proj_zero _).mpr
      have hh : (show ZChain W d from push (down (X := W) (Y := Y) F b) d (w - ∑ i, z i)) = old := by
        let D : ZChain (DeckSpec.Space F b) d →ₗ[ℤ] ZChain W d := push (down (X := W) (Y := Y) F b) d
        change D (w - ∑ i, z i) = old
        change D w = old + ∑ i, D (z i) at hw
        rw [map_sub,map_sum,hw,add_sub_cancel_right]
      intro s hs
      exact (congrArg (fun c : ZChain W d => c s) hh).trans (ho s hs))
  let a : ZChain (DeckSpec.Space F b) d →ₗ[ℤ] RingOf (Pi1 Y b) :=
    Finsupp.llift _ ℤ ℤ _ fun s => bar (u (front (Nat.add_zero d) s)) * v (back (Nat.add_zero d) s)
  change a (w - ∑ i, z i) = 0 at h
  rw [map_sub,map_sum,sub_eq_zero] at h
  exact h

theorem vertexCoordinate {G : Type} [Group G] {s B R L D : TubeSpec.Arrow G}
    {q : Diagram s B R} {l : Diagram L R D}
    {H : Chains G} {f : SimpleMaps.Map B.dst H} {π : Seq s.dst H D.dst}
    (hf : SeamComparisonsSpec.Blocks q l f π) (n : ℤ) (x : B.dst.V n) :
    ((q.dst.e n).symm x).1 = ((π.e n).symm (f.app n x)).1 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (q.dst.e n).surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := (l.dst.e n).surjective b
  rw [hf.1,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

end IndexGeometry.TOP08.SeamCapDefect
end

noncomputable section
namespace IndexGeometry.TOP08.SeamCapDefect
open DeckSpec hiding component
open SimpleMaps DualCells KernelDualitySpec SeamCapDefectSpec KernelDuality.Faces
open P202.Cellular P202Specs.Topology TubeSpec.Conclusion
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open FlagComparison FlagCap SeamComparisonsSpec
section Compare
variable {T : Type} [TopologicalSpace T] {d : ℕ}

lemma emptyZero {x : ZChain T d} (h : supported ∅ x) : x = 0 := by
  by_contra hn
  obtain ⟨s,hs⟩ := Finsupp.support_nonempty_iff.mpr hn
  exact h s hs (base d)

/-- Two generators of integral homology agree up to a unit and a boundary. -/
lemma generators {x y : ZChain T d}
    (hx : SeamBoundaryClassesSpec.Generates x) (hy : SeamTopSpec.Generator y) :
    ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ ∃ c : ZChain T (d+1), x - i • y = integralD T d c := by
  let A : Set T := ∅
  let L := relK A
  obtain ⟨_,t,a,ht,ha⟩ := hx
  obtain ⟨_,u,b,hu,hb⟩ := hy
  let e : ℤ ≃ₗ[ℤ] ℤ := a.trans b.symm
  let i := e 1
  have hi : IsUnit i := by
    refine isUnit_of_dvd_one ⟨e.symm 1, Eq.symm ?_⟩
    calc
      _ = e.symm (e 1 • (1 : ℤ)) := by rw [map_smul]; rfl
      _ = 1 := by simp
  refine ⟨i,Int.isUnit_iff.mp hi,?_⟩
  have h : L.homologyπ d (t - i • u) = 0 := by
    change L.homologyπ d t = a 1 at ha
    change L.homologyπ d u = b 1 at hb
    erw [map_sub,map_zsmul,ha,hb,← map_zsmul b,sub_eq_zero]
    simp [i,e]
  have hzero := P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (L.sc d) (t - i • u)
  change _ ↔ ∃ z, L.d ((ComplexShape.down ℕ).prev d) d z = L.iCycles d (t - i • u) at hzero
  rw [show (ComplexShape.down ℕ).prev d = d+1 by simp] at hzero
  obtain ⟨z,hz⟩ := hzero.mp h
  obtain ⟨c,rfl⟩ := proj_surj A (d+1) z
  change ZChain T (d+1) at c
  change L.iCycles d t = (projK A).f d x at ht
  change L.iCycles d u = (projK A).f d y at hu
  rw [map_sub,map_zsmul,ht,hu] at hz
  refine ⟨c,sub_eq_zero.mp (emptyZero ((proj_zero A _).mp ?_))⟩
  rw [map_sub,map_sub,map_zsmul,← proj_boundary,sub_eq_zero]
  exact hz.symm

def total {V : Type} [AddCommGroup V] (f : DualCells.S T d → V) :
    ZChain T d →ₗ[ℤ] V := Finsupp.llift _ ℤ ℤ _ f

lemma onSingle {V : Type} [AddCommGroup V] (f : DualCells.S T d → V) (s) :
    total f (Finsupp.single s 1) = f s := by simp [total]

lemma bySimplex (P : ZChain T d → Prop)
    (ha : ∀ a b, P a → P b → P (a+b))
    (hz : ∀ i : ℤ, ∀ a, P a → P (i • a))
    (hs : ∀ s, P (Finsupp.single s 1)) (h0 : P 0) (x) : P x := by
  rw [← x.sum_single,Finsupp.sum]
  apply Finset.sum_induction _ _ ha h0
  intro s _
  simpa using hz (x s) _ (hs s)

open P202Specs.SingularChains (face)
lemma totalBoundary {V : Type} [AddCommGroup V] (f : DualCells.S T d → V)
    (s : DualCells.S T (d+1)) :
    total f (integralD T d (Finsupp.single s 1)) =
      ∑ i : Fin (d+2), (-1 : ℤ)^i.val • f (face i s) := by
  have E : integralD T d (Finsupp.single s 1) =
      ∑ i : Fin (d+2), (-1 : ℤ)^i.val • Finsupp.single (face i s) (1 : ℤ) :=
    P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
  simp only [E,map_sum,map_zsmul,onSingle]

lemma totalComm {G : Type} [Group G] {B : Chains G} {r : Read T B} (hr : Comm r)
    (x : ZChain T (d+1)) :
    total (r d) (integralD T d x) = B.d d (total (r (d+1)) x) := by
  induction x using bySimplex with
  | ha a b h k => rw [map_add,map_add,h,k,map_add,map_add]
  | hz i a h => rw [map_zsmul,map_zsmul,h,map_zsmul,map_zsmul]
  | h0 => erw [map_zero,map_zero,map_zero]
  | hs s =>
    rw [totalBoundary,onSingle]
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact (congrFun (hr d j) s).symm

variable {Y : Type} [TopologicalSpace Y] {b : Y} {p : C(T,Y)}
    {B : Chains (Pi1 Y b)} {u v : Reading (DeckSpec.Space p b) B}
    {N : ∀ n : ℕ, DualCells.S (DeckSpec.Space p b) n → B.V (n+1)}

lemma totalHomotopy (h : HomotopyOn p u v N) (x : ZChain (DeckSpec.Space p b) (d+1)) :
    total (u (d+1)) x - total (v (d+1)) x =
      B.d (d+1) (total (N (d+1)) x) + total (N d) (integralD _ d x) := by
  induction x using bySimplex with
  | ha a b h k =>
    simp only [map_add]
    rw [add_sub_add_comm,h,k,add_add_add_comm]
  | hz i a h => simp only [map_zsmul,← smul_sub,h,smul_add]
  | h0 => erw [map_zero,map_zero,map_zero,map_zero]; simp
  | hs s =>
    rw [totalBoundary,onSingle,onSingle,onSingle]
    exact h.2.2 d s

open SmoothPDSpec (push)
abbrev send {U : Type} [TopologicalSpace U] (f : C(T,U)) (d : ℕ) :
    ZChain T d →ₗ[ℤ] ZChain U d := push f d

lemma sendD {U : Type} [TopologicalSpace U] (f : C(T,U)) (x : ZChain T (d+1)) :
    integralD U d (send f (d+1) x) = send f d (integralD T d x) :=
  congrArg (fun h => ModuleCat.Hom.hom h x)
    (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom f) d)

/-- Transport the generator comparison through the specified homotopy on the seam. -/
lemma representatives {U : Type} [TopologicalSpace U] (f : C(U,DeckSpec.Space p b))
    {x y : ZChain U d} (hx : SeamBoundaryClassesSpec.Generates x)
    (hy : SeamTopSpec.Generator y) (h : HomotopyOn p u v N) (hv : Comm v) (hd : 0 < d) :
    ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ ∃ a, total (u d) (send f d x) -
      i • total (v d) (send f d y) = B.d d a := by
  obtain ⟨i,hi,c,hc⟩ := generators hx hy
  have he : total (u d) (send f d x) - total (v d) (send f d x) =
      B.d d (total (N d) (send f d x)) := by
    cases d with
    | zero => omega
    | succ d =>
      have hz : integralD U d x = 0 := emptyZero hx.1
      have hh := totalHomotopy h (send f (d+1) x)
      rw [sendD,hz,map_zero,map_zero,add_zero] at hh
      exact hh
  refine ⟨i,hi,total (N d) (send f d x) + (show B.V ((d : ℤ)+1) from total (v (d+1)) (send f (d+1) c)),?_⟩
  erw [map_add,← he,← totalComm hv,sendD,← hc,map_sub,map_zsmul,map_sub,map_zsmul]
  abel
end Compare

section Eval
variable {T U : Type} [TopologicalSpace T] [TopologicalSpace U] {G : Type} [Group G]
  {d a : ℕ}

/-- A constant back vertex factors out on the right in the group ring. -/
lemma pairOnProduct (f : C(T,U)) (x : ZChain T d) (r : DualCells.S U d → Fin a → ℤ[G])
    (v : Test U G 0) (c : ℤ[G]) (hv : ∀ s, v (SmoothCapTorsion.post f s) = c)
    (j : Fin a) :
    pair (send f d x) (Nat.add_zero d) (component r j) v =
      bar (total r (send f d x) j) * c := by
  erw [pair_map f]
  have hf (s : DualCells.S T d) : front (Nat.add_zero d) s = s :=
    P202.AlexanderWhitney.interval_self s
  have ht : total r (send f d x) = total (r ∘ SmoothCapTorsion.post f) x := by
    induction x using bySimplex with
    | h0 => rw [map_zero,map_zero,map_zero]
    | ha a b h k => rw [map_add,map_add,h,k,map_add]
    | hz i a h => rw [map_zsmul,map_zsmul,h,map_zsmul]
    | hs s =>
      have e : send f d (Finsupp.single s 1) = Finsupp.single (SmoothCapTorsion.post f s) 1 :=
        push_basis f s 1
      rw [e,onSingle,onSingle]
      rfl
  rw [ht]
  simp only [pair,Function.comp_apply,hv,hf,component,total,Finsupp.llift_apply,
    Finsupp.lift_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,map_sum,map_zsmul,
    Finset.sum_mul,smul_mul_assoc]
end Eval
open TubeSpec JointTopology.Homotopy
section Points
open SeamComparisonsSpec IndexGeometry.GEO12
variable {Y : Type} [TopologicalSpace Y] [CWStructure Y] {b : Y}
    {M : Manifold} [CWStructure M] {m : ℕ}
    {s B R L D : TubeSpec.Arrow (Pi1 Y b)}
    {S V old : Subcomplex M} {A Q : Subcomplex Y} {h : C(M,Y)}
    {q : Diagram s B R} {l : Diagram L R D} {γ : Bases M b s}
    {v : Fin m → Y} {idx : Fin m ≃ Fin (s.dst.r 0)}
    {rS : Reading (DeckSpec.Space (h.comp (inclusion S)) b) s.src}
    {rV : Reading (DeckSpec.Space (h.comp (inclusion V)) b) B.src}
    {rY : Reading (IdSpace b) B.dst}

open TubeSpec
def vertex (q : Diagram s B R) :
    B.src.V 0 →ₗ[ℤ[Pi1 Y b]] s.dst.V 0 :=
  (LinearMap.fst _ _ _).comp (((q.dst.e 0).symm.toLinearMap).comp (B.chain.app 0))

variable {T : Type} [TopologicalSpace T] {d : ℕ}
    (hs : Support S V old A Q h q l γ v idx rS rV rY)
    (a : C(T,DeckSpec.Space (h.comp (inclusion S)) b))
    (f : C(T,V)) (ha : ∀ t, (a t).val.1.val = (f t).val)

def extendLift (a : C(T,DeckSpec.Space (h.comp (inclusion S)) b)) (f : C(T,V)) (ha : ∀ t, (a t).val.1.val = (f t).val) : C(T,DeckSpec.Space (h.comp (inclusion V)) b) :=
  ⟨fun t => ⟨(f t,(a t).val.2),(congrArg h (ha t).symm).trans (a t).property⟩,
    (f.continuous.prodMk (continuous_snd.comp (continuous_subtype_val.comp a.continuous))).subtype_mk _⟩

include hs in
lemma frontRead (x : ZChain T d) :
    total (rV d) (send (extendLift a f ha) d x) =
      q.src.e d (total (rS d) (send a d x),0) := by
  let g := extendLift a f ha
  let j := SeamTopSpec.inc q.src
  change total (rV d) (send g d x) = j.app d (total (rS d) (send a d x))
  induction x using bySimplex with
  | h0 => simp only [map_zero]
  | ha x y h k => simp only [map_add,h,k]
  | hz i x h => simp only [map_zsmul,h]
  | hs x =>
    have hx (t) : (DualCells.eval (SmoothCapTorsion.post g x) t).val.1.val ∈ S.carrier :=
      (ha (DualCells.eval x t)) ▸ (a (DualCells.eval x t)).val.1.property
    obtain ⟨y,hy,hr⟩ := hs.1 d (SmoothCapTorsion.post g x) hx
    have he : y = SmoothCapTorsion.post a x := by
      apply (P202Specs.SingularChains.simplexEquiv _ _).injective
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext ((congrArg Prod.fst (hy t)).trans (ha (DualCells.eval x t)).symm)
      · have he := congrArg Prod.snd (hy t)
        exact he
    rw [he] at hr
    erw [push_basis g,push_basis a,onSingle,onSingle]
    exact hr

include hs in
lemma backRead (i : Fin m) (w : HCover.Spec.Total b)
    (hw : ∀ t, γ.2 0 (idx i) t = (v i,w)) (hw' : ∀ t, (a t).val.2 = w)
    (hv : ∀ t, h (f t).val = v i) (o : T) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ x : DualCells.S T 0,
      vertex q (rV 0 (SmoothCapTorsion.post (extendLift a f ha) x)) =
        e • Pi.single (idx i) 1 := by
  obtain ⟨e,he,hr⟩ := pointRead hs i
  let g := extendLift a f ha
  let z := lift (h.comp (inclusion V)) (g o)
  have hz (t) : (lift (h.comp (inclusion V)) (g t)).val = (v i,w) :=
    Prod.ext (hv t) (hw' t)
  refine ⟨e,he,?_⟩
  intro x
  have hx (t) : (DualCells.eval (SmoothCapTorsion.post g x) t).val.1.val ∈ S.carrier :=
    (ha (DualCells.eval x t)) ▸ (a (DualCells.eval x t)).val.1.property
  have eq := hr z (fun t => (hw t).trans (hz o).symm) (hv o) 1 _ hx (fun t => by
    rw [DeckChains.move_one]
    exact Subtype.ext ((hz (DualCells.eval x t)).trans (hz o).symm))
  rw [show LocalSpec.unitG b 1 = 1 from MonoidAlgebra.one_def.symm,one_smul] at eq
  change ((q.dst.e 0).symm (B.chain.app 0 (rV 0 (SmoothCapTorsion.post g x)))).1 = _
  rw [eq,LinearEquiv.symm_apply_apply]

open SeamBoundaryClassesSpec IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open CoreSpec KTheoryFoundations.RelativeObstructionStages
include hs in
/-- Lift one product on its marked sheet and record its front and back evaluations. -/
lemma piece {k : ℕ} (hk : 2 ≤ k) {ω : Orientations}
    {tubes : Fin m → Tube M (k+1) (k+1)} {c : SeamTopSpec.Product s.ker k m}
    (hm : Marked tubes S ω h γ c v idx rS)
    (hh : ∀ i x, h (attach (tubes i) x) = v i)
    (i : Fin m) (g : C(ProductSphere k,V))
    (hg : ∀ t, (g t).val = attach (tubes i) (t.1,rim t.2))
    (x : ZChain (ProductSphere k) (2*k)) (hx : Generates x) :
    let F := h.comp (inclusion V)
    ∃ (z : ZChain (DeckSpec.Space F b) (2*k)) (t r : s.src.V (2*k : ℕ)) (e j : ℤ),
      send (down (X := TopCat.of V) (Y := TopCat.of Y) F b) (2*k) z = send g (2*k) x ∧
      c.fund i = s.model.e (2*k : ℕ) (0,t) ∧
      (e = 1 ∨ e = -1) ∧ (j = 1 ∨ j = -1) ∧
      (∃ a, r - j • t = s.src.d (2*k : ℕ) a) ∧
      ∀ l' i', pair z (Nat.add_zero (2*k)) (component (rV (2*k)) l')
        (fun u => vertex q (rV 0 u) (idx i')) =
        bar (q.src.e (2*k : ℕ) (r,0) l') * (e • (Pi.single (idx i) 1 : s.dst.V 0)) (idx i') := by
  intro F
  letI := subcomplexCWStructure S
  obtain ⟨u,cw,P,E,_,⟨N,hN⟩,hE⟩ := hm
  obtain ⟨w,L',o,gm,gl,y,hw,hL,_,_,hy,_,_,hc⟩ := hE i
  have ha (t) : (L' t).val.1.val = (g t).val :=
    (congrArg Prod.fst (hL t)).trans (hg t).symm
  let G := extendLift L' g ha
  obtain ⟨e,he,heb⟩ := backRead hs L' g ha i w hw (fun t => congrArg Prod.snd (hL t))
    (fun t => (congrArg h (hg t)).trans (hh i _)) (o,o)
  obtain ⟨j,hj,aj,haj⟩ := representatives L' hx hy hN
    (read_comm (X := TopCat.of S) (Y := TopCat.of Y) E) (by omega)
  refine ⟨send G (2*k) x,total (SeamComparisonsSpec.read E (2*k)) (send L' (2*k) y),
    total (rS (2*k)) (send L' (2*k) x),e,j,?_,?_,he,hj,⟨aj,haj⟩,?_⟩
  · exact SmoothCapTorsion.Cell.push_comp G (down (X := TopCat.of V) (Y := TopCat.of Y) F b)
      g (fun _ => rfl) x
  · have htotal (z : ZChain _ (2*k)) :
        total (SeamComparisonsSpec.read E (2*k)) z =
          fun j => z.sum fun t m => m • SeamComparisonsSpec.read E (2*k) t j := by
      funext j
      simp [total,Finsupp.sum,Finset.sum_apply]
    rw [htotal]
    exact hc
  · intro l' i'
    rw [pairOnProduct G x (rV (2*k)) _ ((e • (Pi.single (idx i) 1 : s.dst.V 0)) (idx i'))
      (fun s => congrFun (heb s) (idx i')),frontRead hs L' g ha]
end Points
open SmoothPD.Adjoint (sign sign_sq sign_mul sign_nat)

lemma signs (d : ℕ) (b e j : ℤ) (he : e = 1 ∨ e = -1) (hj : j = 1 ∨ j = -1) :
    ∃ a : ℤ, sign a * ((-1 : ℤ)^(d+1) * (e * j)) = sign b := by
  have aux (x : ℤ) (h : x = 1 ∨ x = -1) : ∃ a, sign a = x := by
    rcases h with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨s,rfl⟩ := aux e he
  obtain ⟨t,rfl⟩ := aux j hj
  rw [← sign_nat,SmoothPD.Adjoint.sign_mul s t,SmoothPD.Adjoint.sign_mul]
  exact ⟨b + (((d+1 : ℕ) : ℤ) + (s+t)),by rw [← SmoothPD.Adjoint.sign_mul, mul_assoc,sign_sq, mul_one]⟩

lemma diagSum {G : Type} [Group G] {m a : ℕ} (idx : Fin m ≃ Fin a)
    (x : Fin m → ℤ[G]) (e : Fin m → ℤ) (i : Fin m) :
    (∑ r, x r * (e r • (Pi.single (idx r) 1 : Fin a → ℤ[G])) (idx i)) =
      e i • x i := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.smul_apply,Pi.single_eq_same,mul_smul_comm,mul_one]
  · intro j _ hj
    rw [Pi.smul_apply,Pi.single_eq_of_ne (idx.injective.ne hj.symm),smul_zero,mul_zero]
  · simp

open Preferred KernelSpec
/-- The same sign corrects the evaluation on every mixed cycle. -/
lemma correct {G : Type} [Group G] {s B R : TubeSpec.Arrow G}
    (q : Diagram s B R) (hs : Stalk s.dst 0)
    {d : ℕ} {Z U C : Chains G}
    (p : SmoothPDSpec.Dual (d+1) B.src Z)
    (p' : SmoothPDSpec.Dual (d+1) B.dst U)
    {u : SimpleMaps.Map U Z} (hu : Pull p p' B.chain u)
    (e : CoFiber u C) (X : Z.V 1) (y : U.V 0)
    (hx : C.d 0 (e.e 0 (X,y)) = 0)
    (r t : s.src.V d) (a b m j : ℤ)
    (ha : sign a * ((-1 : ℤ)^(d+1) * (m * j)) = sign b)
    (hr : ∃ w, r - j • t = s.src.d d w) :
    sign a • (∑ i, X (p.index d 1 (by omega) i) *
      ((-1 : ℤ)^(d+1) • (m • bar (q.src.e d (r,0) i)))) =
      sign b • KernelDuality.ev (p.index d 1 (by omega)) X (q.src.e d (t,0)) := by
  obtain ⟨w,hw⟩ := hr
  have he := mixedBoundary q hs p p' hu e X y hx w
  rw [← hw,show (r - j • t,(0 : R.src.V d)) = (r,0) - j • (t,(0 : R.src.V d)) by
    ext <;> simp,map_sub,map_zsmul] at he
  simp only [KernelDuality.ev,Pi.sub_apply,Pi.smul_apply,map_sub,map_zsmul,mul_sub,
    mul_smul_comm,Finset.sum_sub_distrib,← Finset.smul_sum,sub_eq_zero] at he
  simp only [KernelDuality.ev,mul_smul_comm,← Finset.smul_sum]
  rw [he,smul_smul m,smul_smul ((-1 : ℤ)^(d+1)),smul_smul,ha]

open KTheoryFoundations.RelativeObstructionStages IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec CoreSpec
set_option maxHeartbeats 8000000 in
theorem defect : SeamCapDefectSpec.statement := by
  intro Y _ _ _ _ X ξ k m hk hm A Q z hz hd hs P a v hv hQ ha g h hg hp J hJ hb T hf U S V hu hS hV b ω s B R L D γ δ ρ ε σ q l _ _ _ _ _ _ _ r j _ _ _ _ _ c idx hc
  intro n F O K hO hK x w u v₀ cw M C r₀ d Z p cap hx hw _ _ _ _ had L₀ tab
  letI := T.cw
  letI := subcomplexCWStructure V
  letI := cw
  obtain ⟨st,E,J',_,_,y,t,z',cy,U',T',Z',H,e,j',k',f,π,η,_,_,_,_,_,_,_,_,hf',_,_,_,rS,hmk,sup⟩ := had
  obtain ⟨g',xs,old,he,hxs,ho,hbd⟩ := SeamBoundaryClasses.proof hk hm A Q z hz hd hs P a v hv hQ ha
    g h hg hp J hJ hb T hf U S V hu hS hV K hK x hx
  have hh (i) (t) : h (attach (a i) t) = v i := by
    simpa using (hJ 1 i t).trans (hg i t)
  have hold (x) (h : x ∈ T.sub.carrier) : _ := hb 1 x (by rwa [T.carrier] at h)
  have hold' : ∀ x, x ∈ T.sub.carrier → h x ∈ A.carrier := by
    intro x hx
    simpa using hold x hx
  choose zs ts rs es js hzs using fun i => piece sup hk hmk hh i (g' i) (he i) (xs i) (hxs i)
  let pr := down (X := TopCat.of V) (Y := TopCat.of Y) F b
  have hdown : send pr (2*k) (integralD _ (2*k) w) =
      old + ∑ i, send pr (2*k) (zs i) := by
    have hw' : send pr (2*k+1) w = x.val := hw
    rw [← sendD,hw']
    refine hbd.trans (congrArg (old + ·) (Finset.sum_congr rfl (fun i _ => (hzs i).1.symm)))
  have hold0 : ∀ t, ¬ PDSpec.inside ((inclusion V) ⁻¹' T.sub.carrier) t → old t = 0 :=
    by rw [T.carrier]; exact fun t ht => Classical.byContradiction fun H => ht (ho t (Finsupp.mem_support_iff.mpr H))
  have hzero (t : DualCells.S (DeckSpec.Space F b) 0)
      (ht : ∀ y, (DualCells.eval t y).val.1 ∈ (inclusion V) ⁻¹' T.sub.carrier) :
      vertex q (SeamComparisonsSpec.read r₀ 0 t) = 0 := by
    have hu := oldRead sup hf' hold' t ht
    change ((q.dst.e 0).symm (B.chain.app 0 (SeamComparisonsSpec.read r₀ 0 t))).1 = 0
    rw [vertexCoordinate hf',hu,map_zero]
    rfl
  let β := (k : ℤ) - ((k : ℤ)+1)/2
  choose ds hds using fun i => signs (2*k) β (es i) (js i) (hzs i).2.2.1 (hzs i).2.2.2.1
  refine ⟨ts,fun i => (hzs i).2.1,?_⟩
  intro Z₂ C₂ p₂ u₂ hp₂ e₂
  refine ⟨ds,?_⟩
  intro X₁ y₀ hxy i
  have hv' := pushedGood (W := TopCat.of V) (Y := TopCat.of Y) r₀ (vertex q) (idx i)
    ((inclusion V) ⁻¹' T.sub.carrier) hzero
  have hsum (l') := descendSum (W := TopCat.of V) (Y := TopCat.of Y) r₀ hv' l'
    (integralD _ (2*k) w) zs old hold0 hdown
  have hlin := linearDefect (W := TopCat.of V) (Y := TopCat.of Y) r₀ w p tab (vertex q) (idx i) X₁
  refine (congrArg (fun z => sign (ds i) • z) hlin).trans ?_
  refine Eq.trans ?_ (correct q st p p₂ hp₂ e₂ X₁ y₀ hxy (rs i) (ts i) _ β _ _ (hds i) (hzs i).2.2.2.2.1)
  apply congrArg (fun z => sign (ds i) • z)
  apply Finset.sum_congr rfl
  intro l' _
  apply congrArg (fun z => X₁ (p.index (2*k : ℕ) 1 (by omega) l') * ((-1 : ℤ)^(2*k+1) • z))
  refine (hsum l').trans ?_
  refine Eq.trans ?_ (diagSum idx (fun j => bar (q.src.e (2*k : ℕ) (rs j,0) l')) es i)
  exact Finset.sum_congr rfl (fun j _ => (hzs j).2.2.2.2.2 l' i)

end IndexGeometry.TOP08.SeamCapDefect
end
