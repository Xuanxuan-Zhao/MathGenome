import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeCenterImages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X,Y)} {x : X} {k m : ℕ}

/-- Each translated disk can be obtained by a homotopy with prescribed
marked trace. Reverse the motion along the inverse loop. -/
lemma whisker (p : Path x x) (b : relativeCube k _ (base f x)) :
    ∃ a, along p a b := by
  let d : Path (base f x) (base f x) := p.map
    (show Continuous (fun w => base f w) from (bottom f).continuous.subtype_mk _)
  let H := C1_3.move d.symm b
  refine ⟨_,H.toHomotopy.symm,fun t => ⟨?_,(H.trace (unitInterval.symm t)).2⟩⟩
  intro z hz
  exact ((H.trace (unitInterval.symm t)).1 z hz).trans
    (congrArg Subtype.val (congrArg d (unitInterval.symm_symm t)))

variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℤ[G] W]

/-- An additive subgroup stable under deck transformations is a submodule. -/
lemma stable (S : AddSubgroup W) (h : ∀ g : G, ∀ w ∈ S,
    MonoidAlgebra.single g (1 : ℤ) • w ∈ S) (r : ℤ[G]) (w : W) (hw : w ∈ S) :
    r • w ∈ S := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact h g w hw
  | add a b ha hb => rw [add_smul]; exact S.add_mem ha hb
  | smul n a ha => rw [smul_assoc]; exact S.zsmul_mem ha n

/-- Induction on relative homotopy classes using only the auxiliary
equivalence's additive law and its marked loop formula. -/
theorem diskInduction [L : Group (relativePi k _ (base f x))]
    (e : relativePi k _ (base f x) ≃ W)
    (add : ∀ a b, e (a*b) = e a + e b)
    (φ : Pi1 X x → G) (surj : Function.Surjective φ)
    (act : ∀ (p : Path x x) (a b : relativeCube k _ (base f x)), along p a b →
      e (cls a) = MonoidAlgebra.single (φ (loopClass p)) (1 : ℤ) • e (cls b))
    (a : Fin m → relativeCube k _ (base f x))
    (span : Submodule.span ℤ[G] (Set.range fun i => e (cls (a i))) = ⊤)
    (S : Subgroup (relativePi k _ (base f x)))
    (gen : ∀ i, cls (a i) ∈ S)
    (move : ∀ (p : Path x x) (u v : relativeCube k _ (base f x)), along p u v →
      cls v ∈ S → cls u ∈ S) : ∀ z, z ∈ S := by
  have one : e 1 = 0 := by simpa using (add 1 1)
  let B : AddSubgroup W :=
    { carrier := e '' S
      zero_mem' := ⟨1,S.one_mem,one⟩
      add_mem' := by
        rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
        exact ⟨_,S.mul_mem hu hv,add u v⟩
      neg_mem' := by
        rintro _ ⟨u,hu,rfl⟩
        refine ⟨_,S.inv_mem hu,eq_neg_of_add_eq_zero_left ?_⟩
        rw [← add,inv_mul_cancel,one] }
  have deck : ∀ g : G, ∀ w ∈ B, MonoidAlgebra.single g (1 : ℤ) • w ∈ B := by
    rintro g _ ⟨z,hz,rfl⟩
    obtain ⟨l,rfl⟩ := surj g
    obtain ⟨p,rfl⟩ := P202.Topology.loopClass_surjective l
    induction z using Quotient.inductionOn with
    | _ v =>
      obtain ⟨u,hu⟩ := whisker (f := f) p v
      exact ⟨_,move p u v hu hz,act p u v hu⟩
  let D : Submodule ℤ[G] W := { B.toAddSubmonoid with smul_mem' := stable B deck }
  have h : Submodule.span ℤ[G] (Set.range fun i => e (cls (a i))) ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,gen i,rfl⟩
  rw [span] at h
  intro z
  obtain ⟨u,hu,eq⟩ : e z ∈ D := h Submodule.mem_top
  exact e.injective eq ▸ hu


section
variable {U K R : Arrow G} (u : Diagram U K R)

/-- An included centre gives a cycle without a target filling. -/
def included {i : ℤ} (y : U.src.V i) (hy : out U.src i y = 0)
    (hz : U.chain.app i y = 0) : cycles K.ker i :=
  ⟨K.model.e i (0,u.src.e i (y,0)), by
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
    apply (out_zero K.ker j _).mpr
    rw [K.model.bd,u.left,hz,u.src.inc,(out_zero U.src j y).mp hy]
    simp⟩

def centreSpan {i : ℤ} (c : Fin m → U.src.V i)
    (h : ∀ l, out U.src i (c l) = 0) (q : ∀ l, U.chain.app i (c l) = 0) :=
  Submodule.span ℤ[G] (Set.range fun l =>
    (Submodule.Quotient.mk (included u (c l) (h l) (q l)) : homology K.ker i))

theorem ofSpan {i : ℤ} (c : Fin m → U.src.V i)
    (h : ∀ l, out U.src i (c l) = 0) (q : ∀ l, U.chain.app i (c l) = 0)
    (top : centreSpan u c h q = ⊤) : CenterImages u (i-1) := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
  rw [add_sub_cancel_right]
  exact ⟨m,c,fun l => included u (c l) (h l) (q l),
    fun l => ⟨(out_zero U.src j _).mp (h l),q l,rfl⟩,top⟩
end

/-- Transfer generation to a second additive, loop-equivariant map.
Only membership for each marked disk must be checked geometrically. -/
theorem transfer [L : Group (relativePi k _ (base f x))]
    (e : relativePi k _ (base f x) ≃ W)
    (add : ∀ a b, e (a*b) = e a + e b)
    (φ : Pi1 X x → G) (surj : Function.Surjective φ)
    (act : ∀ (p : Path x x) (a b : relativeCube k _ (base f x)), along p a b →
      e (cls a) = MonoidAlgebra.single (φ (loopClass p)) (1 : ℤ) • e (cls b))
    (a : Fin m → relativeCube k _ (base f x))
    (span : Submodule.span ℤ[G] (Set.range fun i => e (cls (a i))) = ⊤)
    {D : Type} [Group D] {V : Type} [AddCommGroup V] [Module ℤ[D] V]
    (t : relativePi k _ (base f x) → V) (ht : Function.Surjective t)
    (plus : ∀ a b, t (a*b) = t a + t b)
    (deck : ∀ (p : Path x x) (u v : relativeCube k _ (base f x)), along p u v →
      ∃ d : D, t (cls u) = MonoidAlgebra.single d (1 : ℤ) • t (cls v))
    (S : Submodule ℤ[D] V) (marked : ∀ i, t (cls (a i)) ∈ S) : S = ⊤ := by
  have one : t 1 = 0 := by simpa using plus 1 1
  let A : Subgroup (relativePi k _ (base f x)) :=
    { carrier := t ⁻¹' S
      one_mem' := show t 1 ∈ S by rw [one]; exact S.zero_mem
      mul_mem' := fun {u v} hu hv => show t (u*v) ∈ S by rw [plus]; exact S.add_mem hu hv
      inv_mem' := fun {u} hu => by
        have h : t u⁻¹ = -t u := eq_neg_of_add_eq_zero_left (by rw [← plus,inv_mul_cancel,one])
        change t u⁻¹ ∈ S
        rw [h]
        exact S.neg_mem hu }
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨z,rfl⟩ := ht y
  apply diskInduction e add φ surj act a span A marked _ z
  intro p u v hv h
  obtain ⟨d,hd⟩ := deck p u v hv
  change t (cls u) ∈ S
  rw [hd]
  exact S.smul_mem _ h

section
variable {U K R : TubeSpec.Arrow G} (u : Diagram U K R)
    {p : Seq U.ker K.ker R.ker} (ind : Induced u p)

include ind in
/-- The reduction of the local kernel lets us work with *any* local
cycle. In particular the lift and orientation in a disk comparison need
not be those used in the ordered reduction. -/
theorem localImage {c : Fin m → U.src.V k}
    (h : ∀ i, out U.src k (c i) = 0) (q : ∀ i, U.chain.app k (c i) = 0)
    (red : TubeLocalKernelsSpec.Reduction U k c)
    (z : cycles K.ker k) (x : cycles U.ker k)
    (hx : z.val = p.e k (x.val,0)) :
    (Submodule.Quotient.mk z : homology K.ker k) ∈ centreSpan u c h q := by
  obtain ⟨D,d,e,_,zero,he,ht⟩ := red
  obtain ⟨g,_,H,hH⟩ := (torsionExistsIff d).mp ⟨_,ht⟩
  have proj (y : U.ker.V k) (hy : out U.ker k y = 0) :
      y = d.app k (g.app k y) + U.ker.d k (H k y) := by
    suffices ∀ i (y : U.ker.V i), out U.ker i y = 0 →
        y = d.app i (g.app i y) + U.ker.d i (H i y) from this k y hy
    intro i
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
    intro v hv
    have eq := hH j v
    rw [(out_zero _ _ _).mp hv,map_zero,add_zero] at eq
    exact eq
  let a : D.V k →ₗ[ℤ[G]] K.ker.V k :=
    (p.e k).toLinearMap ∘ₗ LinearMap.inl _ _ _ ∘ₗ d.app k
  have eq (i) : a (Pi.single (e i) 1) = (included u (c i) (h i) (q i)).val := by
    change p.e k (d.app k _,0) = _
    rw [he]
    have r := ind k 0 (c i) 0 0
    simpa only [included,show R.model.e k (0,0) = 0 from map_zero _,
      show u.dst.e (↑k+1) (0,0) = 0 from map_zero _] using r
  have closed : ∀ y, a y ∈ cycles K.ker k := by
    intro y
    rw [← (Pi.basisFun ℤ[G] (Fin (D.r k))).sum_repr y,map_sum]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [map_smul,Pi.basisFun_apply,eq]
    exact Submodule.smul_mem _ _ (included u (c i) (h i) (q i)).property
  let b := a.codRestrict (cycles K.ker k) closed
  let t := (LinearMap.range (intoCycles K.ker k)).mkQ.comp b
  have mem (y) : t y ∈ centreSpan u c h q := by
    rw [← (Pi.basisFun ℤ[G] (Fin (D.r k))).sum_repr y,map_sum]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [map_smul,Pi.basisFun_apply]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨i,congrArg (LinearMap.range (intoCycles K.ker k)).mkQ (Subtype.ext (eq i).symm)⟩
  suffices (Submodule.Quotient.mk z : homology K.ker k) = t (g.app k x.val) by
    rw [this]
    apply mem
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨p.e (↑k+1) (H k x.val,0),Subtype.ext ?_⟩
  change K.ker.d k _ = z.val - p.e k (d.app k (g.app k x.val),0)
  rw [p.inc,hx,eq_sub_iff_add_eq,← map_add,Prod.mk_add_mk,zero_add,add_comm,
    ← proj _ x.property]
end

open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
open private orient from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization

section
variable [CWStructure X] {b : Y} {A : Subcomplex X} {ω : Orient} {l : Choices f b A}
  [CWStructure (DeckSpec.Space f b)] {C : Chains (Pi1 Y b)}

/-- Reorient all cellular layers, retaining the actual CW structure, subcomplex
and chosen characteristic lifts. -/
def reframe (P : Frame f b A ω l) (η : Orient) (s : ℕ → ℤˣ)
    (hs : ∀ n, ω n 1 = (s n : ℤ) • η n 1) : Frame f b A η l :=
  let u (n : ℕ) := DistribMulAction.toLinearEquiv ℤ[Pi1 Y b] (Rows b A n) (s n)
  { P with
    coord := fun n => (P.coord n).trans (u n).toAddEquiv
    gen := by
      intro n c
      change (s n : ℤ) • P.coord n _ = _
      rw [← map_zsmul,← P.gen n c,hs]
      exact congrArg (P.coord n) (map_zsmul _ _ _).symm
    equivariant := by
      intro n g y
      change u n (P.coord n _) = _ • u n (P.coord n y)
      rw [P.equivariant,map_smul]
    diff := fun n => (u n).toLinearMap ∘ₗ P.diff n ∘ₗ (u (n+1)).symm.toLinearMap
    boundary_eq := by
      intro n y
      change u n (P.diff n ((u (n+1)).symm (u (n+1) (P.coord (n+1) y)))) =
        u n (P.coord n _)
      rw [LinearEquiv.symm_apply_apply,P.boundary_eq] }

structure Reading (P : Frame f b A ω l) (C : Chains (Pi1 Y b)) where
  neg : ∀ i, i < 0 → C.r i = 0
  read : ∀ n : ℕ, Rows b A n ≃ₗ[ℤ[Pi1 Y b]] C.V n
  bd : ∀ (n : ℕ) u, C.d n (read (n+1) u) = read n (P.diff n u)

def reread {P : Frame f b A ω l} (e : Enumeration P C) (η : Orient) (s : ℕ → ℤˣ)
    (hs : ∀ n, ω n 1 = (s n : ℤ) • η n 1) : Reading (reframe P η s hs) C :=
  let u (n : ℕ) := DistribMulAction.toLinearEquiv ℤ[Pi1 Y b] (Rows b A n) (s n)
  { neg := e.negative
    read := fun n => (u n).symm.trans (readRows (e.index n))
    bd := by
      intro n z
      change C.d n (readRows _ ((u (n+1)).symm z)) =
        readRows _ ((u n).symm (u n (P.diff n ((u (n+1)).symm z))))
      erw [enumBoundary e n,LinearEquiv.symm_apply_apply] }

end

end IndexGeometry.TOP08.TubeCenterImages
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology P202.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace M] {b : Y}
open private orient from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization

def η : Orient := DeckChains.coneCoordinates.{0}.choose
def signs (ω : Orient) (n : ℕ) : ℤˣ := (orient (ω n) (η n)).choose
lemma signs_spec (ω : Orient) (n : ℕ) : ω n 1 = (signs ω n : ℤ) • η n 1 :=
  (orient (ω n) (η n)).choose_spec

section
variable [CWStructure X] {r : C(X,Y)} {A : Subcomplex X} {ω : Orient} {l : Choices r b A}
  [CWStructure (DeckSpec.Space r b)] {C : Chains (Pi1 Y b)} {P : Frame r b A ω l}

lemma inv_read (e : Enumeration P C) (n : ℕ) (i : Fin (C.r n)) :
    ((reread e η (signs ω) (signs_spec ω)).read n).symm (Pi.single i 1) =
      (signs ω n : ℤ) • Finsupp.single (e.index n i) 1 := by
  rw [← readRows_single (b := b) (e.index n) i]
  change (signs ω n : ℤ) • (readRows (e.index n)).symm (readRows _ _) = _
  rw [LinearEquiv.symm_apply_apply]

end
section
variable [CWStructure X] [CWStructure Z] {f : C(X,Z)} {p : C(Z,Y)} {i : C(X,M)}
  {ω : Orient} {T : Marked M b}

def Records (hf : IsCellular f) (i : C(X,M)) (p : C(Z,Y)) (ω : Orient) (T : Marked M b) :
    letI := Cells.cwStructure f hf
    let J := bottomSubcomplex f hf
    ∀ {l : Choices (p.comp (retract f)) b J}
      [CWStructure (DeckSpec.Space (p.comp (retract f)) b)]
      {Q : Frame (p.comp (retract f)) b J η l}, RowModel Q T.ker → Prop := by
  letI := Cells.cwStructure f hf
  let J := bottomSubcomplex f hf
  dsimp only
  intro l _ Q m
  exact
    (∀ (n : ℕ) (a : Fin (T.src.r n)), ∃ c : RelCell J (n+1),
      m.high n (T.model.e n (0,Pi.single a 1)) =
        (signs ω n : ℤ) • Finsupp.single c 1 ∧
      ∀ z, ∃ x : X, ((l (n+1) c).val z).val.1 =
        cylinder f (x,(DiskCylinder.parametrization n z).2) ∧
        (i x,((l (n+1) c).val z).val.2) = T.source n a (DiskCylinder.parametrization n z).1) ∧
    (∀ (n : ℕ) (a : Fin (T.dst.r (n+1))), ∃ c : RelCell J (n+1),
      m.high n (T.model.e n (Pi.single a 1,0)) =
        (signs ω (n+1) : ℤ) • Finsupp.single c 1 ∧
      ∀ z, ∃ y : Z, ((l (n+1) c).val z).val.1 = top f y ∧
        (p y,((l (n+1) c).val z).val.2) = T.target (n+1) a z)

set_option maxHeartbeats 6000000 in
theorem markedRows [CWStructure Y] [ConnectedSpace Y]
    (hf : IsCellular f) (ha : Real ω i p f (emptySubcomplex X) (emptySubcomplex Z) T) :
    letI := Cells.cwStructure f hf
    let J := bottomSubcomplex f hf
    ∃ (l : Choices (p.comp (retract f)) b J)
      (_ : CWStructure (DeckSpec.Space (p.comp (retract f)) b))
      (Q : Frame (p.comp (retract f)) b J η l) (m : RowModel Q T.ker),
      Records hf i p ω T m := by
  let := Cells.cwStructure f hf
  let J := bottomSubcomplex f hf
  let A := emptySubcomplex X
  let B := emptySubcomplex Z
  let C := T.src
  let D := T.dst
  let K := T.ker
  let c := T.model
  let a := T.chain
  obtain ⟨_,_,l,k,W,W',P,R,e,d,m,⟨⟨F,hF,z,hm⟩,_⟩,he,src,dst⟩ := ha
  let s := signs ω
  have hs := signs_spec ω
  let u := reread e η s hs
  let v := reread d η s hs
  let P' := reframe P η s hs
  let R' := reframe R η s hs
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨cw,l',Q,topIdx,prIdx,w,L,H,⟨⟨F',hF',z',hw⟩,_⟩,ht,hr,htt,hrr,_,topRow,prRow,d₀,ds⟩ :=
    DeckChains.coneCoordinates.{0}.choose_spec f hf p b A B hp emptySubcomplex_carrier emptySubcomplex_carrier l k P' R'
  have hFF : F' = F := by
    have heq : F'.map = F.map := ContinuousMap.ext (fun y => Subtype.ext ((z' y).trans (z y).symm))
    cases F'; cases F; congr
  subst F'
  have comm (n : ℕ) (y) : a.app n (u.read n y) = v.read n (w n y) := by
    obtain ⟨x,rfl⟩ := (P'.coord n).surjective y
    rw [hw]
    let U := DistribMulAction.toLinearEquiv ℤ[Pi1 Y b] (Rows b A n) (s n)
    let V := DistribMulAction.toLinearEquiv ℤ[Pi1 Y b] (Rows b B n) (s n)
    change a.app n (readRows (e.index n) (U.symm (U (P.coord n x)))) =
      readRows (d.index n) (V.symm (V (R.coord n _)))
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,enumApp e d m a he,hm]
    rfl
  let : IsEmpty (Fin (C.r (-1))) := by rw [u.neg _ (by omega)]; infer_instance
  let : Unique (C.V (-1)) := inferInstanceAs (Unique (Fin (C.r (-1)) → ℤ[Pi1 Y b]))
  let lo : K.V (-1) ≃ₗ[ℤ[Pi1 Y b]] Rows b J 0 :=
    (((c.e (-1)).symm.trans LinearEquiv.prodUnique).trans (v.read 0).symm).trans L
  let hi : ∀ n : ℕ, K.V n ≃ₗ[ℤ[Pi1 Y b]] Rows b J (n+1) := fun n =>
    ((c.e n).symm.trans (((v.read (n+1)).symm).prodCongr (u.read n).symm)).trans (H n)
  have high (n : ℕ) y x : hi n (c.e n (y,x)) =
      H n ((v.read (n+1)).symm y,(u.read n).symm x) := by
    simp only [hi, LinearEquiv.trans_apply]
    erw [LinearEquiv.symm_apply_apply (c.e n)]
    rfl
  let : CWStructure (DeckSpec.Space (p.comp (retract f)) b) := cw
  refine ⟨l',cw,Q,⟨?_,lo,hi,?_,?_⟩,?_⟩
  · intro i hi'
    obtain ⟨σ,_⟩ := c.basis i
    have ht := Fintype.card_congr σ
    simp [v.neg (i+1) (by omega),u.neg i (by omega)] at ht
    exact ht.symm
  · intro y
    obtain ⟨⟨y,x⟩,rfl⟩ := (c.e 0).surjective y
    obtain ⟨y,rfl⟩ := (v.read 1).surjective y
    obtain ⟨x,rfl⟩ := (u.read 0).surjective x
    have low (p q) : lo (c.e (-1) (p,q)) = L ((v.read 0).symm p) := by
      change L ((v.read 0).symm ((c.e (-1)).symm (c.e (-1) (p,q))).1) = _
      rw [LinearEquiv.symm_apply_apply]
    erw [high 0,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,c.bd (-1),low,
      v.bd 0,comm 0,← map_add,map_neg,LinearEquiv.symm_apply_apply,map_neg,
      ← d₀,LinearEquiv.apply_symm_apply]
  · intro n y
    obtain ⟨⟨y,x⟩,rfl⟩ := (c.e (n+1)).surjective y
    obtain ⟨y,rfl⟩ := (v.read (n+2)).surjective y
    obtain ⟨x,rfl⟩ := (u.read (n+1)).surjective x
    erw [high (n+1),LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,c.bd n,
      high n,v.bd (n+1),comm (n+1),u.bd n,← map_add,map_neg,
      LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    apply (H n).symm.injective
    rw [LinearEquiv.symm_apply_apply,map_neg,ds]
    simp [P',R']
    exact ⟨rfl,rfl⟩
  · constructor
    · intro n j
      refine ⟨prIdx n (e.index n j),?_,?_⟩
      · change hi n (c.e n (0,Pi.single j 1)) = _
        rw [high,map_zero,show (u.read n).symm (Pi.single j 1) = _ from inv_read e n j]
        rw [← prRow n,← map_zsmul,Prod.smul_mk,smul_zero]
      · intro t
        refine ⟨characteristic X n (e.index n j).val (DiskCylinder.parametrization n t).1,?_,?_⟩
        · exact ((l' _ _).property t).trans (by rw [hr]; rfl)
        · rw [src,hrr]
    · intro n j
      refine ⟨topIdx (n+1) (d.index (n+1) j),?_,?_⟩
      · change hi n (c.e n (Pi.single j 1,0)) = _
        rw [high,map_zero,show (v.read (n+1)).symm (Pi.single j 1) = _ from inv_read d (n+1) j]
        rw [← topRow n,← map_zsmul,Prod.smul_mk,smul_zero]
      · intro t
        refine ⟨characteristic Z (n+1) (d.index (n+1) j).val t,?_,?_⟩
        · exact ((l' _ _).property t).trans (by rw [ht]; rfl)
        · rw [dst,htt]
end
end IndexGeometry.TOP08.TubeCenterImages
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : C(X,Y)} {x : X} {k m : ℕ}

open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
open private simpleBottom cylinderMap cylinderConnected piComp piHomotopy weakOf from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
open private loops from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
open P202.Topology
set_option maxHeartbeats 4000000 in
theorem vanishing [CWStructure X] [CWStructure Y] [PathConnectedSpace X] [ConnectedSpace Y]
    {b : Y} {n : ℕ} {K : Marked X b} {ω : Orient}
    (ha : Real ω (.id X) (.id Y) f (emptySubcomplex X) (emptySubcomplex Y) K)
    (hi : Function.Bijective (inducedAt f x))
    (hc : relativeConnected (n+1) (Set.range (bottom f))) :
    ∀ i : ℤ, i < (n : ℤ)+1 → Subsingleton (homology K.ker i) := by
  let := Cells.cwStructure f ha.1
  obtain ⟨l,cw,Q,m,_⟩ := markedRows ha.1 ha
  let p := projMap (retract f) b
  let A := Set.range (bottom f)
  let : CWStructure (DeckSpec.Space (retract f) b) := cw
  let := C1_6.cwGenerated (DeckSpec.Space (retract f) b)
  have canon := (Covering.cw Y).2.2.2 b
  let : SimplyConnectedSpace (HCover.Spec.Total b) := canon.1
  obtain ⟨hp,F,_⟩ := Covering.transport (retractEquivalence f) _ canon.2.1.1
  let : SimplyConnectedSpace (DeckSpec.Space (retract f) b) := F.simplyConnectedSpace
  let : SimplyConnectedSpace (p ⁻¹' A : Set _) := simpleBottom f x b hi hp
  obtain ⟨w⟩ := (inferInstance : Nonempty (p ⁻¹' A : Set _))
  have hB : Q.B.carrier = p ⁻¹' A := by
    rw [Q.carrier,bottomSubcomplex_carrier]
    rfl
  obtain ⟨van,_⟩ := liftedHurewicz (p := p) (A := A) (covering_to_library hp) w n hc
  apply (rowVanishing m n ?_).1
  intro i hi'
  change Subsingleton ((HDiskClass.Spec.R i).obj
    (P202Specs.RelativeFundamentalClass.boundaryPair _ Q.B.carrier))
  rw [hB]
  exact van i hi'

theorem movedConnectivity {Z : Type} [TopologicalSpace Z] [PathConnectedSpace X]
    [PathConnectedSpace Z] (j : ContinuousMap.HomotopyEquiv Y Z) (g : C(X,Z))
    (H : (j.toFun.comp f).Homotopy g) (hi : Function.Bijective (inducedAt f x))
    (hc : relativeConnected k (Set.range (bottom f))) :
    Function.Bijective (inducedAt g x) ∧ relativeConnected k (Set.range (bottom g)) := by
  have hj : Function.Bijective (inducedAt (j.toFun.comp f) x) := by
    rw [piComp]
    exact (loops _ (weakOf j) _).comp hi
  obtain ⟨F,s,fb,hw,hr⟩ := cylinderMap f g (.refl X) j H
  exact ⟨piHomotopy _ _ H x hj,cylinderConnected f g x x k hc F s (fb x) hw hr⟩

open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeAdaptedSpec

theorem adaptedVanishing {N : Manifold} [PathConnectedSpace N] {n : ℕ}
    {t : Fin m → Tube N (n+1+1) (n+1+1)} (A : Adapted t)
    [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (R : Subcomplex X) (B Q : Subcomplex Y) (j : C(X,Y)) (r : C(Y,X))
    (z : TubeTargetSpec.Hrel R.carrier (2*(n+1)+1))
    (transport : TubeTargetSpec.Transport R B j r m (n+1) z)
    (f : C(N,X)) (x : N) (hi : Function.Bijective (inducedAt f x))
    (hc : relativeConnected (n+1) (Set.range (bottom f)))
    (g : C(N,Y)) (H : (j.comp f).Homotopy g) (b : Y) (T : Models A Q B b g) :
    letI := A.pair.cw
    ∀ i : ℤ, i < ↑(n+1 : ℕ) → Subsingleton (homology T.data.k.ker i) := by
  let := A.pair.cw
  obtain ⟨_,_,_,_,hj,⟨hr,_⟩,_⟩ := transport
  have eq : r.comp j = ContinuousMap.id X := ContinuousMap.ext hj
  let e : ContinuousMap.HomotopyEquiv X Y := ⟨j,r,by rw [eq],⟨hr.symm⟩⟩
  let := (Covering.cw Y).2.1
  obtain ⟨bi,conn⟩ := movedConnectivity e T.h (H.trans T.H) hi hc
  exact vanishing T.data.total bi conn

open HDiskClass.Spec P202Specs.RelativeFundamentalClass
open private inducedProduct from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators

/-- The isomorphism takes every actual based lift to the pushforward of
one common primitive volume. Multiplication uses the supplied cube law. -/
theorem geometricHurewicz {Z E : Type} [TopologicalSpace Z] [TopologicalSpace E]
    [CompactlyGeneratedSpace E] [PathConnectedSpace E] {p : C(E,Z)}
    (hp : IsCoveringMap p) {A : Set Z} [SimplyConnectedSpace (p ⁻¹' A : Set E)]
    (w : (p ⁻¹' A : Set E)) {n : ℕ} (hc : relativeConnected (n+1) A)
    [L : Group (relativePi (n+1) A (imagePoint p w))] (hl : laws L) :
    ∃ (t : relativePi (n+1) A (imagePoint p w) ≃ (R (n+2)).obj (boundaryPair E (p ⁻¹' A)))
      (v : Volume.{0} (n+1)), (∃ d : Volume.{0} (n+1) ≃ₗ[ℤ] ℤ, d v = 1) ∧
      (∀ a b, t (a*b) = t a + t b) ∧
      ∀ (a : relativeCube (n+1) A (imagePoint p w)) (u : relativeCube (n+1) _ w),
        p.comp u.val = a.val → t (cls a) = (R (n+2)).map (rep u) v := by
  obtain ⟨_,z,h,_,_,prim,hf,_,ha,_,_,_,_,hr,_⟩ := TOP05.integralHurewicz.{0}
  obtain ⟨hb,hh,_⟩ := coverIso p hp A w n hc h hr
  let d := Equiv.ofBijective _ hb
  let t := d.symm.trans (Equiv.ofBijective _ hh)
  obtain ⟨M,hM,_⟩ := C1_2.groups E _ w n
  let := M
  refine ⟨t,z n,prim n,?_,?_⟩
  · intro a b
    have eq : d.symm (a*b) = d.symm a * d.symm b := by
      apply d.injective
      rw [d.apply_symm_apply]
      have hmul : d (d.symm a * d.symm b) = d (d.symm a) * d (d.symm b) :=
        inducedProduct p (Set.mapsTo_preimage p A) (x := w) (y := imagePoint p w) rfl hM hl _ _
      rw [hmul,d.apply_symm_apply,d.apply_symm_apply]
    change h n E _ w (d.symm (a*b)) = h n E _ w (d.symm a) + h n E _ w (d.symm b)
    rw [eq,ha n E _ w M hM]
  · intro a u hu
    have eq : d.symm (cls a) = cls u := d.symm.eq_symm_apply.mp
      (congrArg (Quotient.mk _) (Subtype.ext hu.symm))
    change h n E _ w (d.symm (cls a)) = _
    rw [eq,hf]

open scoped unitInterval
theorem loopLift {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    {r : C(Z,B)} {b : B} (hp : P202Specs.Topology.Covering (projMap r b))
    (w : DeckSpec.Space r b) (l : Path (projMap r b w) (projMap r b w)) :
    ∃ (g : Pi1 B b) (γ : Path w (DeckSpec.move g w)), ∀ t, projMap r b (γ t) = l t := by
  obtain ⟨L,⟨hL,h0⟩,_⟩ := pathLifting _ _ _ hp l.toContinuousMap w l.source.symm
  have eq : w.val.1 = (L 1).val.1 := ((hL 1).trans l.target).symm
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive w.val.2 (L 1).val.2
    (w.property.symm.trans ((congrArg r eq).trans (L 1).property))
  exact ⟨g,⟨L,h0,Subtype.ext (Prod.ext eq.symm hg.symm)⟩,hL⟩

variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℤ[G] W]
open CategoryTheory
set_option maxHeartbeats 3000000 in
/-- Test generation in cover homology on one based lift of each of the
original disks. The deck element for a whisker is determined by its lift. -/
theorem coverCriterion {n : ℕ} [L : Group (relativePi (n+1) _ (base f x))]
    (hl : laws L) (e : relativePi (n+1) _ (base f x) ≃ W)
    (add : ∀ a b, e (a*b) = e a + e b)
    (φ : Pi1 X x → G) (surj : Function.Surjective φ)
    (act : ∀ (p : Path x x) (a b : relativeCube (n+1) _ (base f x)), along p a b →
      e (cls a) = MonoidAlgebra.single (φ (loopClass p)) (1 : ℤ) • e (cls b))
    (a : Fin m → relativeCube (n+1) _ (base f x))
    (span : Submodule.span ℤ[G] (Set.range fun i => e (cls (a i))) = ⊤)
    {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    {r : C(Z,B)} {b : B}
    [CompactlyGeneratedSpace (DeckSpec.Space r b)] [PathConnectedSpace (DeckSpec.Space r b)]
    (hp : P202Specs.Topology.Covering (projMap r b))
    {A : Set Z} [SimplyConnectedSpace ((projMap r b) ⁻¹' A : Set _)]
    (w : ((projMap r b) ⁻¹' A : Set _)) (hc : relativeConnected (n+1) A)
    (F : C(MappingCylinder.Space f,Z))
    (s : Set.MapsTo F (Set.range (bottom f)) A)
    (fb : F (bottom f x) = projMap r b w.val)
    (bw : Function.Bijective (induced (n+1) F s (x := base f x)
      (y := imagePoint (projMap r b) w) fb))
    {V : Type} [AddCommGroup V] [Module ℤ[Pi1 B b] V]
    (cmp : V ≃+ (R (n+2)).obj (boundaryPair _ ((projMap r b) ⁻¹' A)))
    (decks : ∀ (g : Pi1 B b) z, cmp (MonoidAlgebra.single g (1 : ℤ) • z) =
      (R (n+2)).map (show boundaryPair _ ((projMap r b) ⁻¹' A) ⟶
        boundaryPair _ ((projMap r b) ⁻¹' A) from
        ⟨TopCat.ofHom (DeckChains.moving r b g),fun _ h => h⟩) (cmp z))
    (S : Submodule ℤ[Pi1 B b] V)
    (marked : ∀ v : Volume.{0} (n+1), (∃ d : Volume.{0} (n+1) ≃ₗ[ℤ] ℤ, d v = 1) →
      ∀ i, ∃ u : relativeCube (n+1) _ w, (projMap r b).comp u.val = F.comp (a i).val ∧
        cmp.symm ((R (n+2)).map (rep u) v) ∈ S) : S = ⊤ := by
  let p := projMap r b
  let y := imagePoint p w
  let push (u : relativeCube (n+1) _ (base f x)) : relativeCube (n+1) A y :=
    ⟨F.comp u.val,admissible_comp F s fb u.property⟩
  let D := Equiv.ofBijective _ bw
  obtain ⟨M,hM,_⟩ := C1_2.groups Z A y n
  let := M
  have cov := covering_to_library hp
  obtain ⟨t,v,hv,plus,eval⟩ := geometricHurewicz (p := p) cov w hc hM
  let T := (D.trans t).trans cmp.symm.toEquiv
  refine transfer e add φ surj act a span T T.surjective ?_ ?_ S ?_
  · intro u v'
    change cmp.symm (t (D (u*v'))) = cmp.symm (t (D u)) + cmp.symm (t (D v'))
    have eq : D (u*v') = D u * D v' := inducedProduct F s (x := base f x) (y := y) fb hl hM u v'
    rw [eq,plus,map_add]
  · rintro q u u' ⟨H,hH⟩
    let l : Path (p w.val) (p w.val) :=
      ((q.map (bottom f).continuous).map F.continuous).cast fb.symm fb.symm
    obtain ⟨g,γ,hγ⟩ := loopLift hp w.val l
    obtain ⟨d,hd⟩ := liftCube (p := p) cov w (push u)
    obtain ⟨d',hd'⟩ := liftCube (p := p) cov w (push u')
    have mve := movingDisk (p := p) cov w (push u) (push u') d d' hd hd'
      (DeckChains.moving r b g) (fun _ => rfl) (fun _ h => h) γ
      ((ContinuousMap.Homotopy.refl F).comp H)
      (fun t z hz => (congrArg F ((hH t).1 z hz)).trans (hγ t).symm)
      (by
        rintro t z (hj|ht)
        · change F (H (t,z)) ∈ A
          rw [(hH t).1 _ hj]
          exact s (Set.mem_range_self _)
        · exact s ((hH t).2 _ ht)) (n+2)
    refine ⟨g,cmp.injective ?_⟩
    change cmp (cmp.symm (t (cls (push u)))) =
      cmp (MonoidAlgebra.single g (1 : ℤ) • cmp.symm (t (cls (push u'))))
    rw [decks,cmp.apply_symm_apply,cmp.apply_symm_apply,eval _ d hd,eval _ d' hd',mve]
    rfl
  · intro i
    obtain ⟨u,hu,h⟩ := marked v hv i
    change cmp.symm (t (cls (push (a i)))) ∈ S
    rw [eval _ u hu]
    exact h
end IndexGeometry.TOP08.TubeCenterImages
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages.Motion
open scoped unitInterval
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec
open JointTopology.Homotopy HRel.Spec P202.Topology.MappingCylinder
open Path.Homotopic.Quotient
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]

lemma square {a b c d : X} (p : Path a b) (q : Path b d) (u : Path a c) (v : Path c d)
    (D : I × I → X) (hc : Continuous D)
    (hp : ∀ t, D (0,t) = p t) (hq : ∀ t, D (t,1) = q t)
    (hu : ∀ t, D (t,0) = u t) (hv : ∀ t, D (1,t) = v t) :
    (mk p).trans (mk q) = (mk u).trans (mk v) := by
  let H : p.toContinuousMap.Homotopy v.toContinuousMap := ⟨⟨D,hc⟩,hp,hv⟩
  have e := Path.Homotopic.map_trans_evalAt H Path.id
  rw [← mk_trans,← mk_trans,eq]
  obtain ⟨K⟩ := e
  refine ⟨(K.pathCast p.source.symm v.target.symm).cast ?_ ?_⟩
  · apply Path.ext
    funext t
    change (Path.trans _ _ t) = _
    rw [Path.trans_apply,Path.trans_apply]
    split
    · rfl
    · exact hq _
  · apply Path.ext
    funext t
    change (Path.trans _ _ t) = _
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact hu _
    · rfl

lemma cancel {a b c d e f g : X}
    (p : Path a b) (u : Path b c) (v : Path c d)
    (l : Path b e) (s : Path a f) (r : Path f e) (h : Path e g) (w : Path f d)
    (e₁ : (mk p).trans (mk l) = (mk s).trans (mk r))
    (e₂ : (mk u).trans ((mk v).trans ((mk w).symm.trans ((mk r).trans (mk h)))) =
      (mk l).trans (mk h)) :
    (p.trans u).Homotopic ((s.trans w).trans v.symm) := by
  have aux {x y z : X} (α β : Path.Homotopic.Quotient x y) (γ : Path.Homotopic.Quotient y z)
      (he : α.trans γ = β.trans γ) : α = β := by
    simpa using congrArg (fun δ => Path.Homotopic.Quotient.trans δ γ.symm) he
  rw [← eq,mk_trans,mk_trans,mk_trans,mk_symm]
  apply aux _ _ (mk v)
  apply aux _ _ (mk w).symm
  apply aux _ _ (mk r)
  apply aux _ _ (mk h)
  simp only [trans_assoc,symm_trans,trans_refl,e₂]
  rw [← trans_assoc,e₁]
  simp

def trace {a b : C(S,X)} (F : I × S → X) (h : Continuous F)
    (h₀ : ∀ x, F (0,x) = a x) (h₁ : ∀ x, F (1,x) = b x) : Path a b where
  toFun := (⟨F,h⟩ : C(I × S,X)).curry
  continuous_toFun := ContinuousMap.continuous _
  source' := ContinuousMap.ext h₀
  target' := ContinuousMap.ext h₁

variable [LocallyCompactSpace S]

def onMap {a b : C(S,X)} (f : C(X,Y)) (p : Path a b) : Path (f.comp a) (f.comp b) :=
  trace (fun z => f (p z.1 z.2)) ((f.continuous.comp ((p.continuous.comp continuous_fst).eval continuous_snd)))
    (fun x => by rw [p.source]; rfl) (fun x => by rw [p.target]; rfl)

omit [LocallyCompactSpace S] in
lemma transVal {a b c : C(S,X)} (p : Path a b) (q : Path b c) (t : I) (x : S) :
    p.trans q t x = if h : (t : ℝ) ≤ 1/2 then p ⟨2*t,by
      constructor <;> linarith [t.property.1]⟩ x else q ⟨2*t-1,by
      constructor <;> linarith [t.property.2]⟩ x := by
  rw [Path.trans_apply]
  split <;> rfl

def travel {a b : C(X,Y)} (H : a.Homotopy b) (x : C(S,X)) :
    Path (a.comp x) (b.comp x) :=
  trace (fun z => H (z.1,x z.2)) (by fun_prop) (fun _ => H.apply_zero _) (fun _ => H.apply_one _)

lemma natural {a b : C(X,Y)} (H : a.Homotopy b) {i j : C(S,X)} (p : Path i j) :
    (mk (onMap a p)).trans (mk (travel H j)) =
    (mk (travel H i)).trans (mk (onMap b p)) := by
  let D : C((I × I) × S,Y) := ⟨fun z => H (z.1.1,p z.1.2 z.2),H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk ((p.continuous.comp (continuous_snd.comp continuous_fst)).eval continuous_snd))⟩
  apply square _ _ _ _ D.curry D.curry.continuous
  · exact fun t => ContinuousMap.ext fun x => H.apply_zero _
  · intro t
    apply ContinuousMap.ext
    intro x
    change H (t,p 1 x) = _
    rw [p.target]
    rfl
  · intro t
    apply ContinuousMap.ext
    intro x
    change H (t,p 0 x) = _
    rw [p.source]
    rfl
  · exact fun t => ContinuousMap.ext fun x => H.apply_one _

def rad {n : ℕ} (t : I) (x : Sphere n) : Disk n :=
  ⟨t.val • x.val,by
    have hx : ‖x.val‖ = 1 := by simp
    simpa [Metric.mem_closedBall,norm_smul,hx,abs_of_nonneg t.property.1] using t.property.2⟩

set_option synthInstance.maxHeartbeats 200000 in
lemma crad {n : ℕ} : Continuous (fun z : I × Sphere n => rad z.1 z.2) :=
  (continuous_fst.subtype_val.smul continuous_snd.subtype_val).subtype_mk _

@[simp] lemma rad_zero {n : ℕ} (x : Sphere n) : rad 0 x = center n :=
  Subtype.ext (zero_smul ℝ _)

@[simp] lemma rad_one {n : ℕ} (x : Sphere n) : rad 1 x = rim x :=
  Subtype.ext (one_smul ℝ _)

def wall {n : ℕ} : C(Sphere n,Disk n) := ⟨rim,continuous_subtype_val.subtype_mk _⟩

def ray {n : ℕ} (d : C(Disk n,X)) :
    Path (ContinuousMap.const (Sphere n) (d (center n))) (d.comp wall) :=
  trace (fun z => d (rad z.1 z.2)) (d.continuous.comp crad)
    (fun x => congrArg d (rad_zero x)) (fun x => congrArg d (rad_one x))

def ends (A B : Set X) (p : C(I,X)) := p 0 ∈ A ∧ p 1 ∈ B

lemma append {A B : Set X} {a b c : X} (p : Path a b) (q : Path b c)
    (ha : a ∈ A) (hq : ∀ t, q t ∈ B) :
    p.toContinuousMap.HomotopicWith (p.trans q).toContinuousMap (ends A B) := by
  let φ : I × I → I := fun z => ⟨(1+z.1.val)/2*z.2.val, by
    constructor
    · exact mul_nonneg (by linarith [z.1.property.1]) z.2.property.1
    · nlinarith [z.1.property.2,z.2.property.2,z.2.property.1]⟩
  have hφ : Continuous φ := by unfold φ; fun_prop
  refine ⟨⟨⟨⟨_,(p.trans q).continuous.comp hφ⟩,?_,?_⟩,?_⟩⟩
  · intro t
    change (p.trans q) (φ (0,t)) = p t
    rw [Path.trans_apply,dite_eq_left (by simp [φ]; linarith [t.property.2])]
    congr 1
    apply Subtype.ext
    simp [φ]
  · intro t
    exact congrArg (p.trans q) (show φ (1,t) = t by ext; simp [φ])
  · intro t
    constructor
    · change p.trans q (φ (t,0)) ∈ A
      rw [show φ (t,0) = 0 by ext; simp [φ],Path.source]
      exact ha
    · change p.trans q (φ (t,1)) ∈ B
      rw [Path.trans_apply]
      split
      · rename_i h
        have ht : (φ (t,1)).val = 1/2 := by simp [φ] at h ⊢; linarith [t.property.1]
        convert hq 0 using 1
        rw [q.source]
        refine Eq.trans ?_ p.target
        congr 1
        apply Subtype.ext
        simp [ht]
      · apply hq

lemma reverseEnds {A B : Set X} {p q : C(I,X)} (h : p.HomotopicWith q (ends A B)) :
    (p.comp (⟨unitInterval.symm,by fun_prop⟩ : C(I,I))).HomotopicWith
      (q.comp ⟨unitInterval.symm,by fun_prop⟩) (ends B A) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun z => H (z.1,unitInterval.symm z.2),by fun_prop⟩,
    fun _ => H.apply_zero _,fun _ => H.apply_one _⟩,?_⟩⟩
  intro t
  change H (t,unitInterval.symm 0) ∈ B ∧ H (t,unitInterval.symm 1) ∈ A
  rw [unitInterval.symm_zero,unitInterval.symm_one]
  exact ⟨(H.prop t).2,(H.prop t).1⟩

lemma trim {A B : Set X} {a b c d : X} (p : Path a b) (q : Path b d)
    (u : Path a c) (v : Path c d) (hq : ∀ t, q t ∈ B) (hu : ∀ t, u t ∈ A)
    (h : (p.trans q).Homotopic (u.trans v)) :
    p.toContinuousMap.HomotopicWith v.toContinuousMap (ends A B) := by
  have ha := hu 0
  have hd := hq 1
  rw [u.source] at ha
  rw [q.target] at hd
  refine (append p q ha hq).trans ?_
  obtain ⟨H⟩ := h
  have hh : (p.trans q).toContinuousMap.HomotopicWith (u.trans v).toContinuousMap (ends A B) :=
    ⟨⟨H.toHomotopy,fun t => ⟨by change H (t,0) ∈ A; rw [H.source]; exact ha,
      by change H (t,1) ∈ B; rw [H.target]; exact hd⟩⟩⟩
  apply hh.trans
  have e := (append v.symm u.symm hd (fun t => hu _))
  rw [← Path.trans_symm] at e
  have r := (reverseEnds e).symm
  have aux {x y : X} (a : Path x y) : a.symm.toContinuousMap.comp (⟨unitInterval.symm,by fun_prop⟩ : C(I,I)) = a.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    exact congrArg a (unitInterval.symm_symm t)
  rwa [aux,aux] at r

variable {n : ℕ}

lemma rad_surj (hn : 0 < n) : Function.Surjective (fun z : I × Sphere n => rad z.1 z.2) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro z
  by_cases h : z.val = 0
  · obtain ⟨x,hx⟩ : (Metric.sphere (0 : E n) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    exact ⟨(0,⟨x,hx⟩), (rad_zero _).trans (Subtype.ext h.symm)⟩
  have hnz := norm_ne_zero_iff.mpr h
  let t : I := ⟨‖z.val‖,norm_nonneg _,by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property⟩
  let x : Sphere n := ⟨‖z.val‖⁻¹ • z.val,by
    simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) h⟩
  refine ⟨(t,x),Subtype.ext ?_⟩
  change ‖z.val‖ • (‖z.val‖⁻¹ • z.val) = _
  rw [smul_smul,mul_inv_cancel₀ hnz,one_smul]

def Flat (S : Type) [TopologicalSpace S] (X : Type) [TopologicalSpace X] : Set C(S,X) :=
  {f | ∀ x y, f x = f y}

def Into (S : Type) [TopologicalSpace S] (B : Set X) : Set C(S,X) :=
  {f | ∀ x, f x ∈ B}

lemma cone (hn : 0 < n) (p : C(I,C(Sphere n,X))) (h : p 0 ∈ Flat _ _) :
    ∃ d : C(Disk n,X), ∀ t x, d (rad t x) = p t x := by
  let π : I × Sphere n → Disk n := fun z => rad z.1 z.2
  have hπ : Topology.IsQuotientMap π :=
    crad.isClosedMap.isQuotientMap crad (rad_surj hn)
  have fibre (a b : I × Sphere n) (e : π a = π b) : p a.1 a.2 = p b.1 b.2 := by
    have norm (z : I × Sphere n) : ‖(π z).val‖ = z.1.val := by
      change ‖z.1.val • z.2.val‖ = _
      simp [norm_smul,abs_of_nonneg z.1.property.1]
    have ht : a.1 = b.1 := Subtype.ext ((norm a).symm.trans
      ((congrArg (fun x : Disk n => ‖x.val‖) e).trans (norm b)))
    rcases a with ⟨t,x⟩
    rcases b with ⟨s,y⟩
    change t = s at ht
    subst s
    by_cases ht : t = 0
    · subst t; exact h x y
    have hne : t.val ≠ 0 := fun hz => ht (Subtype.ext hz)
    have ex : x = y := Subtype.ext (smul_right_injective (E n) hne (congrArg Subtype.val e))
    subst y
    rfl
  let d := p.uncurry ∘ Function.surjInv hπ.surjective
  have hd : d ∘ π = p.uncurry := funext fun z =>
    fibre _ _ (Function.surjInv_eq hπ.surjective (π z))
  refine ⟨⟨d,hπ.continuous_iff.mpr (by rw [hd]; exact p.uncurry.continuous)⟩,?_⟩
  exact fun t x => congrFun hd (t,x)

theorem diskMotion (hn : 0 < n) {d e : C(Disk n,X)} {B : Set X}
    {p q : C(I,C(Sphere n,X))} (hd : ∀ t x, d (rad t x) = p t x)
    (he : ∀ t x, e (rad t x) = q t x)
    (H : p.HomotopicWith q (ends (Flat _ _) (Into _ B))) :
    d.HomotopicWith e (fun f => ∀ x, f (rim x) ∈ B) := by
  obtain ⟨H⟩ := H
  let g : C((I × Sphere n) × I,X) :=
    ⟨fun z => H (z.2,z.1.1) z.1.2, (H.continuous.comp
      (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).eval
      (continuous_snd.comp continuous_fst)⟩
  obtain ⟨f,hf⟩ := cone hn g.curry.curry
    (fun x y => ContinuousMap.ext fun t => (H.prop t).1 x y)
  refine ⟨⟨⟨⟨fun z => f z.2 z.1,(f.continuous.comp continuous_snd).eval continuous_fst⟩,
    ?_,?_⟩,?_⟩⟩
  · intro z
    obtain ⟨⟨t,x⟩,rfl⟩ := rad_surj hn z
    exact (DFunLike.congr_fun (hf t x) 0).trans
      ((DFunLike.congr_fun (H.apply_zero t) x).trans (hd t x).symm)
  · intro z
    obtain ⟨⟨t,x⟩,rfl⟩ := rad_surj hn z
    exact (DFunLike.congr_fun (hf t x) 1).trans
      ((DFunLike.congr_fun (H.apply_one t) x).trans (he t x).symm)
  · intro t x
    change f (rim x) t ∈ B
    rw [← rad_one,hf]
    exact (H.prop t).2 x

variable {M Z : Type} [TopologicalSpace M] [TopologicalSpace Z]
def up (g : C(M,Y)) : (bottom g).Homotopy ((top g).comp g) :=
  { toFun := fun z => cylinder g (z.2,z.1)
    continuous_toFun := (cylinder g).continuous.comp continuous_swap
    map_zero_left := fun _ => rfl
    map_one_left := fun x => cylinder_one g x }

def liftTrack {f : C(M,X)} {g : C(M,Y)} {j : C(X,Y)}
    (H : (j.comp f).Homotopy g) : (bottom g).Homotopy ((top g).comp (j.comp f)) :=
  (up g).trans ((ContinuousMap.Homotopy.refl (top g)).comp H.symm)

def compare {f : C(M,X)} {g : C(M,Y)} {j : C(X,Y)}
    (H : (j.comp f).Homotopy g) : C(Space f,Space g) :=
  descend f ((liftTrack H).toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩)
    ((top g).comp j) (fun x => (liftTrack H).apply_one x)

lemma compare_bottom {f : C(M,X)} {g : C(M,Y)} {j : C(X,Y)}
    (H : (j.comp f).Homotopy g) (x : M) : compare H (bottom f x) = bottom g x :=
  (liftTrack H).apply_zero x
end IndexGeometry.TOP08.TubeCenterImages.Motion
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages.Motion
open scoped unitInterval
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec
open JointTopology.Homotopy HRel.Spec P202.Topology.MappingCylinder
open Path.Homotopic.Quotient
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
variable [LocallyCompactSpace S]

omit [LocallyCompactSpace S] in
lemma travels {a b c : C(X,Y)} (H : a.Homotopy b) (K : b.Homotopy c) (x : C(S,X)) :
    travel (H.trans K) x = (travel H x).trans (travel K x) := by
  apply Path.ext
  funext t
  apply ContinuousMap.ext
  intro y
  change H.trans K (t,x y) = _
  rw [ContinuousMap.Homotopy.trans_apply,transVal]
  split <;> rfl

lemma onTrans {a b c : C(S,X)} (p : Path a b) (q : Path b c) (f : C(X,Y)) :
    onMap f (p.trans q) = (onMap f p).trans (onMap f q) := by
  apply Path.ext
  funext t
  apply ContinuousMap.ext
  intro y
  change f ((p.trans q) t y) = _
  rw [transVal,transVal]
  split <;> rfl

lemma onSymm {a b : C(S,X)} (p : Path a b) (f : C(X,Y)) :
    onMap f p.symm = (onMap f p).symm := by
  apply Path.ext
  rfl

variable {M : Type} [TopologicalSpace M] {f : C(M,X)} {g : C(M,Y)} {j : C(X,Y)}
  {n : ℕ}

lemma liftEnd (H : (j.comp f).Homotopy g) {e a : C(S,M)} {z : Y}
    (u : Path e a) (r : Path (ContinuousMap.const S z) ((j.comp f).comp e))
    (w : Path (ContinuousMap.const S z) (g.comp a))
    (he : (travel H a).Homotopic ((onMap (j.comp f) u).symm.trans (r.symm.trans w))) :
    mk (travel (liftTrack H) a) = (mk (travel (up g) a)).trans
      ((mk (onMap (top g) w)).symm.trans
        ((mk (onMap (top g) r)).trans (mk (onMap ((top g).comp (j.comp f)) u)))) := by
  unfold liftTrack
  rw [travels,mk_trans]
  have eq' : travel ((ContinuousMap.Homotopy.refl (top g)).comp H.symm) a =
      onMap (top g) (travel H a).symm := by apply Path.ext; rfl
  rw [eq',onSymm,mk_symm]
  have hm := congrArg (fun t => Path.Homotopic.Quotient.map t
    (⟨fun x => (top g).comp x, ContinuousMap.continuous_postcomp _⟩ :
      C(C(S,Y),C(S,Space g)))) (Path.Homotopic.Quotient.eq.mpr he)
  change mk (onMap (top g) (travel H a)) =
    mk (onMap (top g) ((onMap (j.comp f) u).symm.trans (r.symm.trans w))) at hm
  rw [hm,← mk_symm,← onSymm,Path.trans_symm,Path.trans_symm,Path.symm_symm,Path.symm_symm,
    onTrans,onTrans,onSymm,mk_trans,mk_trans,mk_symm,trans_assoc]
  rfl

theorem radialMotion (H : (j.comp f).Homotopy g)
    {e a : C(Sphere n,M)} (u : Path e a) (d : C(Disk n,Space f))
    (hd : ∀ x, d (rim x) = bottom f (e x))
    {z : Y} (hz : j (retract f (d (center n))) = z)
    (r : Path (ContinuousMap.const (Sphere n) z) ((j.comp f).comp e))
    (hr : ∀ t x, r t x = j (retract f (d (rad t x))))
    (w : Path (ContinuousMap.const (Sphere n) z) (g.comp a))
    (hw : ∀ t, w t ∈ Flat _ _)
    (he : (travel H a).Homotopic ((onMap (j.comp f) u).symm.trans (r.symm.trans w))) :
    (ray ((compare H).comp d)).toContinuousMap.HomotopicWith
      (travel (up g) a).symm.toContinuousMap
      (ends (Flat _ _) (Into _ (Set.range (bottom g)))) := by
  let p : Path (ContinuousMap.const (Sphere n) (compare H (d (center n)))) ((bottom g).comp e) :=
    (ray ((compare H).comp d)).cast rfl (ContinuousMap.ext fun x =>
      ((congrArg (compare H) (hd x)).trans (compare_bottom H _)).symm)
  let s : Path (ContinuousMap.const (Sphere n) (compare H (d (center n))))
      ((top g).comp (ContinuousMap.const (Sphere n) z)) :=
    trace (fun t => compare H (slide f (t.1,d (center n)))) (by fun_prop)
      (fun _ => congrArg (compare H) ((slide f).apply_zero _)) (fun _ => by
        rw [(slide f).apply_one]
        exact congrArg (top g) hz)
  have hs : (mk p).trans (mk (travel (liftTrack H) e)) = (mk s).trans (mk (onMap (top g) r)) := by
    let D : C((I × I) × Sphere n,Space g) := ⟨fun z =>
      compare H (slide f (z.1.1,d (rad z.1.2 z.2))),
      (compare H).continuous.comp ((slide f).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (d.continuous.comp (crad.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))))⟩
    apply square _ _ _ _ D.curry D.curry.continuous
    · exact fun t => ContinuousMap.ext fun x => congrArg (compare H) ((slide f).apply_zero _)
    · intro t
      apply ContinuousMap.ext
      intro x
      change compare H (slide f (t,d (rad 1 x))) = _
      rw [rad_one,hd]
      change compare H (cylinder f (e x,max t 0)) = _
      rw [max_eq_left (show (0:I) ≤ t from bot_le)]
      rfl
    · intro t
      apply ContinuousMap.ext
      intro x
      change compare H (slide f (t,d (rad 0 x))) = _
      rw [rad_zero]
      rfl
    · intro t
      apply ContinuousMap.ext
      intro x
      change compare H (slide f (1,d (rad t x))) = top g (r t x)
      rw [(slide f).apply_one,hr]
      rfl
  have h₂ := natural (liftTrack H) u
  rw [liftEnd H u r w he] at h₂
  apply trim p (onMap (bottom g) u) (s.trans (onMap (top g) w)) (travel (up g) a).symm
  · exact fun t x => ⟨u t x,rfl⟩
  · intro t x y
    rw [transVal,transVal]
    split
    · rfl
    · exact congrArg (top g) (hw _ x y)
  · exact cancel _ _ _ _ _ _ _ _ hs h₂

section
variable {B D : TopCat.{0}} {ξ : Oriented B} {m k l : ℕ}
  {P : Representative m ξ} {c : ClassData P (k+1)}
  {τ : Tube P.M (k+1) (k+1)} {T : Triv (target P) c.g l}
  {j : C(B,D)} {g h : C(P.M,D)} {y : D}

def zeroFace (q : ℕ) : C(Sphere q, Face q q) :=
  ⟨fun x => (x,center q),continuous_id.prodMk continuous_const⟩

def core (τ : Tube P.M (k+1) (k+1)) : C(Sphere (k+1),P.M) :=
  ⟨fun x => attach τ (zeroFace _ x),τ.embedded.continuous.comp (zeroFace _).continuous⟩

def attachPath (E : Extension c T τ) : Path c.e (core (P := P) τ) :=
  trace (fun z => E.H (z.1,zeroFace _ z.2)) (by fun_prop)
    (fun x => E.start _) (fun x => E.finish _)

def fillPath (c : ClassData P (k+1)) (j : C(B,D)) :
    Path (ContinuousMap.const (Sphere (k+1)) (j (c.g (center _)))) ((j.comp P.f).comp c.e) :=
  trace (fun z => j (c.g (rad z.1 z.2))) (j.continuous.comp (c.g.continuous.comp crad))
    (fun x => by rw [rad_zero]; rfl) (fun x => by rw [rad_one,c.matchesRim]; rfl)

def movePath (c : ClassData P (k+1)) (τ : Tube P.M (k+1) (k+1))
    (p : Path (j (c.g (center _))) y) (hy : ∀ x, h (core (P := P) τ x) = y) :
    Path (ContinuousMap.const (Sphere (k+1)) (j (c.g (center _)))) (h.comp (core (P := P) τ)) :=
  trace (fun z => p z.1) (p.continuous.comp continuous_fst)
    (fun _ => p.source) (fun x => p.target.trans (hy x).symm)

lemma followsPath (E : Extension c T τ) (p : Path (j (c.g (center _))) y)
    (H : (j.comp P.f).Homotopy g) (J : g.Homotopy h)
    (fixed : ∀ t z, J (t,attach τ z) = g (attach τ z))
    (hy : ∀ z, g (attach τ z) = y)
    (hf : Follows E j p (fun z => H (z.1,attach τ z.2))) :
    ∃ w : Path (ContinuousMap.const (Sphere (k+1)) (j (c.g (center _)))) (h.comp (core (P := P) τ)),
      (∀ t, w t ∈ Flat _ _) ∧
      (travel (H.trans J) (core (P := P) τ)).Homotopic
        ((onMap (j.comp P.f) (attachPath E)).symm.trans ((fillPath c j).symm.trans w)) := by
  have hy' (x) : h (core (P := P) τ x) = y :=
    (J.apply_one _).symm.trans ((fixed 1 _).trans (hy _))
  refine ⟨movePath c τ p hy',fun _ _ _ => rfl,?_⟩
  obtain ⟨A,R,W,hA,hR,hW,eq'⟩ := hf
  have e : travel J (core (P := P) τ) =
      (Path.refl (g.comp (core (P := P) τ))).cast rfl
        (show h.comp (core (P := P) τ) = g.comp (core (P := P) τ) from
          ContinuousMap.ext fun x => (J.apply_one _).symm.trans (fixed 1 _)) := by
    apply Path.ext
    exact funext fun t => ContinuousMap.ext fun x => fixed t _
  rw [travels,e]
  refine ⟨((Path.Homotopy.transRefl (travel H (core (P := P) τ))).pathCast rfl
    (show h.comp (core (P := P) τ) = g.comp (core (P := P) τ) from
      ContinuousMap.ext fun x => (J.apply_one _).symm.trans (fixed 1 _))).cast rfl ?_⟩
  apply Path.ext
  funext t
  apply ContinuousMap.ext
  intro x
  change H (t,attach τ (zeroFace _ x)) = _
  refine (eq' (t,zeroFace _ x)).trans ?_
  rw [ContinuousMap.Homotopy.trans_apply,transVal]
  split
  · exact hA _
  · rw [ContinuousMap.Homotopy.trans_apply,transVal]
    split
    · have aux (s : I) : R (s,zeroFace _ x) = j (c.g (rad s x)) := by
        obtain ⟨u,hu,hr⟩ := hR (s,zeroFace _ x)
        exact hr.trans (congrArg (fun z => j (c.g z)) (Subtype.ext hu))
      exact aux _
    · exact hW _
end
end IndexGeometry.TOP08.TubeCenterImages.Motion
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages.Motion
open scoped unitInterval
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec TubeSpec
open JointTopology.Homotopy HRel.Spec P202.Topology.MappingCylinder
open Path.Homotopic.Quotient
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
variable {U V M : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace M]

def embed (l : C(U,V)) (h : C(M,Y)) (i : C(U,M)) (j : C(V,Y))
    (hh : ∀ x, j (l x) = h (i x)) : C(Space l,Space h) :=
  descend l ((cylinder h).comp ⟨fun z => (i z.1,z.2),by fun_prop⟩)
    ((top h).comp j) (fun x => (cylinder_one h _).trans (congrArg (top h) (hh x).symm))

lemma retractEmbed (l : C(U,V)) (h : C(M,Y)) (i : C(U,M)) (j : C(V,Y))
    (hh : ∀ x, j (l x) = h (i x)) (z : Space l) :
    retract h (embed l h i j hh z) = j (retract l z) := by
  rcases lower_or_top l z with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact (hh x.val.1).symm
  · rfl

open KernelGeneratorsSpec
abbrev Jset (k : ℕ) := HRel.Spec.J k ∪ HRel.Spec.T k
theorem factor {B D : TopCat.{0}} {ξ : Oriented B} {m k n : ℕ}
    {P : Representative m ξ} {c : ClassData P (k+1)} {x : P.M}
    {τ : Tube P.M (k+1) (k+1)} {T : Triv (target P) c.g n}
    {j : C(B,D)} {g h : C(P.M,D)} {y : D}
    (E : Extension c T τ) (p : Path (j (c.g (center _))) y)
    (H : (j.comp P.f).Homotopy g) (J : g.Homotopy h)
    (fixed : ∀ t z, J (t,attach τ z) = g (attach τ z))
    (hy : ∀ z, g (attach τ z) = y)
    (hf : Follows E j p (fun z => H (z.1,attach τ z.2)))
    {d : HMarkedDisk.Spec.Chart k} (hd : HMarkedDisk.Spec.good d)
    {a : relativeCube k _ (base P.f x)} (ha : Represents d a c)
    (l : C(U,V)) (i : C(U,P.M)) (b : C(V,D)) (hb : Function.Injective b)
    (hh : ∀ u, b (l u) = h (i u))
    (α : C(Sphere (k+1),U)) (hα : ∀ z, i (α z) = core (P := P) τ z) :
    ∃ v : C(HMarkedDisk.Spec.Box k,Space l),
      Set.MapsTo v (Jset k) (Set.range (bottom l)) ∧
      ((compare (H.trans J)).comp a.val).HomotopicWith ((embed l h i b hh).comp v)
        (fun f => Set.MapsTo f (Jset k) (Set.range (bottom h))) := by
  let F := compare (H.trans J)
  let δ := HMarkedDisk.Spec.forget d a
  obtain ⟨w,hw,he⟩ := followsPath E p H J fixed hy hf
  have hm := radialMotion (H.trans J) (attachPath E) δ (fun z => (ha.2 z).symm)
    (congrArg j (ha.1 _).symm) (fillPath c j)
    (fun t z => congrArg j (ha.1 _)) w hw he
  have const (z) : b (l (α z)) = y := by
    rw [hh,hα]
    exact (J.apply_one _).symm.trans ((fixed 1 _).trans (hy _))
  let u := (travel (up l) α).symm
  have flat : u 0 ∈ Flat _ _ := by
    rw [u.source]
    intro z z'
    exact congrArg (top l) (hb ((const z).trans (const z').symm))
  obtain ⟨v,hv⟩ := cone (Nat.succ_pos k) u.toContinuousMap flat
  have edge (z) : v (rim z) = bottom l (α z) := by
    rw [← rad_one,hv]
    exact DFunLike.congr_fun u.target z
  let I₀ := embed l h i b hh
  have onRay (t : I) (z) : (I₀.comp v) (rad t z) =
      (travel (up h) (core (P := P) τ)).symm t z := by
    rw [ContinuousMap.comp_apply,hv]
    exact congrArg (fun m => cylinder h (m,unitInterval.symm t)) (hα z)
  obtain ⟨L⟩ := diskMotion (Nat.succ_pos k) (d := F.comp δ)
    (fun _ _ => rfl) onRay hm
  let d' : C(HMarkedDisk.Spec.Box k,Disk (k+1)) := ⟨d,d.continuous⟩
  have rimOf (z) (hz : z ∈ Jset k) : ∃ t, d' z = rim t :=
    ⟨⟨(d z).val,(hd z).mpr hz⟩,rfl⟩
  refine ⟨v.comp d',?_,⟨⟨⟨⟨fun z => L (z.1,d' z.2),by fun_prop⟩,?_,?_⟩,?_⟩⟩⟩
  · intro z hz
    obtain ⟨t,ht⟩ := rimOf z hz
    exact ⟨α t,((congrArg v ht).trans (edge t)).symm⟩
  · intro z
    refine (L.apply_zero _).trans (congrArg F ?_)
    exact congrArg a.val (d.symm_apply_apply z)
  · exact fun z => L.apply_one _
  · intro t z hz
    obtain ⟨s,hs⟩ := rimOf z hz
    change L (t,d' z) ∈ _
    rw [hs]
    exact L.prop t s

open DeckSpec CategoryTheory HDiskClass.Spec P202Specs.RelativeFundamentalClass
open P202Specs.RelativeSingularChains

def includeCover (r : C(X,M)) (s : C(Y,M)) (b : M) (i : C(X,Y))
    (hi : ∀ z, s (i z) = r z) : C(DeckSpec.Space r b, DeckSpec.Space s b) :=
  ⟨fun z => ⟨(i z.val.1,z.val.2),(hi _).trans z.property⟩,
    ((i.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

theorem liftFactor {r : C(X,M)} {s : C(Y,M)} {b : M} {i : C(X,Y)}
    (hi : ∀ z, s (i z) = r z)
    {A : Set X} {B : Set Y} (ab : Set.MapsTo i A B)
    (hp : IsCoveringMap (projMap s b))
    {w : ((projMap s b) ⁻¹' B : Set _)} {k : ℕ} (u : relativeCube k _ w)
    (v : C(HMarkedDisk.Spec.Box k,X)) (hv : Set.MapsTo v (Jset k) A)
    (H : ((projMap s b).comp u.val).HomotopicWith (i.comp v)
        (fun f => Set.MapsTo f (Jset k) B)) :
    let small := boundaryPair _ ((projMap r b) ⁻¹' A)
    let big := boundaryPair _ ((projMap s b) ⁻¹' B)
    let inc : small ⟶ big := ⟨TopCat.ofHom (includeCover r s b i hi),fun _ h => ab h⟩
    ∃ m : disk k ⟶ small, ∀ j, (R j).map (rep u) = (R j).map m ≫ (R j).map inc := by
  obtain ⟨H⟩ := H
  let p := projMap s b
  let F := H.toHomotopy.toContinuousMap
  have h0 (z) : F (0,z) = p (u.val z) := H.apply_zero z
  let L := hp.liftHomotopy F u.val h0
  have proj (t z) : p (L (t,z)) = H (t,z) := congrFun (hp.liftHomotopy_lifts F u.val h0) (t,z)
  have endpt (z) : (L (1,z)).val.1 = i (v z) := (proj 1 z).trans (H.apply_one z)
  let V : C(HMarkedDisk.Spec.Box k,DeckSpec.Space r b) :=
    ⟨fun z => ⟨(v z,(L (1,z)).val.2),
        (hi (v z)).symm.trans ((congrArg s (endpt z).symm).trans (L (1,z)).property)⟩,
      (v.continuous.prodMk (continuous_snd.comp (continuous_subtype_val.comp
        (L.continuous.comp (continuous_const.prodMk continuous_id))))).subtype_mk _⟩
  refine ⟨⟨TopCat.ofHom ⟨fun z => V z.down,V.continuous.comp continuous_uliftDown⟩,
    fun _ hz => hv hz⟩,?_⟩
  intro j
  rw [← Functor.map_comp]
  apply (JointTopology.Singular.relativeHomology_conditional ℤ ℤ (f := rep u)
    (g := _) ?_ (j : ℤ)).1
  refine ⟨{ toFun := fun z => L (z.1,z.2.down)
            continuous_toFun := L.continuous.comp
              (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
            map_zero_left := fun z => hp.liftHomotopy_zero F u.val h0 z.down
            map_one_left := fun z => Subtype.ext (Prod.ext (endpt z.down) rfl) },?_⟩
  intro t z
  change p (L (t,z.val.down)) ∈ B
  rw [proj]
  exact H.prop t z.property
end IndexGeometry.TOP08.TubeCenterImages.Motion
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology P202.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace M] {b : Y}

open JointTopology.CellChains JointTopology.CellComparison HomologicalComplex
open CategoryTheory HDiskClass.Spec
namespace NatRead

variable [CWStructure X] {r : C(X,Y)} {A : Subcomplex X} {ω : Orient} {l : Choices r b A}
  [CWStructure (DeckSpec.Space r b)] {K : Chains (Pi1 Y b)} {P : Frame r b A ω l}

def entry (m : RowModel P K) (n : ℕ) :
    K.V n ≃+ group P.B ℤ ℤ (n+1) :=
  (m.high n).toAddEquiv.trans (P.coord (n+1)).symm

lemma boundaryEntry (m : RowModel P K) (n : ℕ) y :
    entry m n (K.d n y) = -JointTopology.CellChains.boundary P.B ℤ ℤ (n+1) (entry m (n+1) y) := by
  apply (P.coord (n+1)).injective
  change P.coord _ ((P.coord _).symm (m.high n (K.d n y))) = _
  rw [AddEquiv.apply_symm_apply,m.next,map_neg,← P.boundary_eq]
  simp [entry]

lemma closedEntry (m : RowModel P K) (n : ℕ) (y : K.V (n+1)) :
    y ∈ cycles K (n+1) ↔ (window P.B ℤ ℤ (n+2)).g (entry m (n+1) y) = 0 := by
  change out K ((n : ℤ)+1) y = 0 ↔ (complex P.B ℤ ℤ).d (n+1+1)
    ((ComplexShape.down ℕ).next (n+1+1)) (entry m (n+1) y) = 0
  rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (n+1+1) (n+1) by simp)]
  simp only [complex,ChainComplex.of_d]
  rw [out_zero,← (entry m n).map_eq_zero_iff,boundaryEntry,neg_eq_zero]

abbrev cellular (P : Frame r b A ω l) := complex P.B ℤ ℤ

lemma readIso (m : RowModel P K) (n : ℕ) :
    ∃ t : homology K (n+1) ≃+ (cellular P).homology (n+2),
      ∀ z : cycles K (n+1), ∃ w : (cellular P).cycles (n+2),
        (cellular P).iCycles _ w = entry m (n+1) z.val ∧
        t (Submodule.Quotient.mk z) = (cellular P).homologyπ _ w := by
  let W := window P.B ℤ ℤ (n+2)
  have hf : W.f = JointTopology.CellChains.boundary P.B ℤ ℤ (n+2) := by
    change (complex P.B ℤ ℤ).d (n+2+1) (n+2) = _
    simp only [complex, ChainComplex.of_d]
  obtain ⟨u,hu⟩ := concreteComparison K (n+1) W (entry m (n+1)) (entry m (n+2))
    (closedEntry m n) (by rw [hf]; exact boundaryEntry m (n+1))
  let j := (shift P.B ℤ ℤ (n+2)).symm
  refine ⟨u.trans (ShortComplex.homologyMapIso j).toLinearEquiv.toAddEquiv,?_⟩
  intro z
  let v := W.cyclesMk (entry m (n+1) z.val) ((closedEntry m n _).mp z.property)
  have hv : W.iCycles v = entry m (n+1) z.val := W.i_cyclesMk _ _
  refine ⟨ShortComplex.cyclesMap j.hom v,?_,?_⟩
  · change ((cellular P).sc (n+2)).iCycles (ShortComplex.cyclesMap j.hom v) = _
    rw [← ModuleCat.comp_apply,ShortComplex.cyclesMap_i,ModuleCat.comp_apply,hv]
    rfl
  · change ShortComplex.homologyMap j.hom (u _) = _
    rw [hu z v hv,← ModuleCat.comp_apply,ShortComplex.homologyπ_naturality,ModuleCat.comp_apply]
    rfl

def iso (m : RowModel P K) (n : ℕ) :
    homology K (n+1) ≃+ (R (n+2)).obj (total P.B) :=
  (readIso m n).choose.trans
    (((JointTopology.CellChains.comparison.{0,0,0} ℤ ℤ).choose P.B (n+2)).toLinearEquiv.toAddEquiv)

variable [CWStructure Z] {q : C(Z,Y)} {B : Subcomplex Z} {l' : Choices q b B}
  [CWStructure (DeckSpec.Space q b)] {D : Chains (Pi1 Y b)} {Q : Frame q b B ω l'}

lemma push (m : RowModel P K) (d : RowModel Q D) (n : ℕ)
    (F : CellularMap (DeckSpec.Space r b) (DeckSpec.Space q b))
    (h : Set.MapsTo F.map P.B.carrier Q.B.carrier)
    (x : cycles K (↑(n+1 : ℕ))) (y : cycles D (↑(n+1 : ℕ)))
    (he : layerPush P.B Q.B F h (n+2) (entry m (n+1) x.val) = entry d (n+1) y.val) :
    iso d n (Submodule.Quotient.mk y) =
      (R (n+2)).map (onTotal P.B Q.B F h) (iso m n (Submodule.Quotient.mk x)) := by
  obtain ⟨f,ef,nat⟩ := (JointTopology.CellChains.comparison.{0,0,0} ℤ ℤ).choose_spec P.B Q.B F h
  obtain ⟨a,ha,ea⟩ := (readIso m n).choose_spec x
  obtain ⟨c,hc,ec⟩ := (readIso d n).choose_spec y
  have hfc : cyclesMap f (n+2) a = c := by
    apply (ModuleCat.mono_iff_injective ((cellular Q).iCycles (n+2))).mp inferInstance
    rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,ef,ha,hc]
    exact he
  let u := ((JointTopology.CellChains.comparison.{0,0,0} ℤ ℤ).choose P.B (n+2)).hom
  let v := ((JointTopology.CellChains.comparison.{0,0,0} ℤ ℤ).choose Q.B (n+2)).hom
  change v ((readIso d n).choose (Submodule.Quotient.mk y)) =
    (R (n+2)).map (onTotal P.B Q.B F h) (u ((readIso m n).choose (Submodule.Quotient.mk x)))
  rw [ea,ec,← hfc]
  refine Eq.trans (congrArg v (congrArg (fun t : (cellular P).cycles (n+2) ⟶ (cellular Q).homology (n+2) => t a) (homologyπ_naturality f (n+2)).symm)) ?_
  exact congrArg (fun t : (cellular P).homology (n+2) ⟶ _ =>
    t ((cellular P).homologyπ _ a)) (nat (n+2))

lemma equivariant (m : RowModel P K) (n : ℕ) (g : Pi1 Y b) (z) :
    iso m n (MonoidAlgebra.single g (1 : ℤ) • z) =
      (R (n+2)).map (onTotal P.B P.B (P.action.act g) (P.action.stable g)) (iso m n z) := by
  obtain ⟨x,rfl⟩ := (LinearMap.range (intoCycles K (n+1))).mkQ_surjective z
  let a := MonoidAlgebra.single g (1 : ℤ)
  apply push m m n _ _ x (a • x)
  change leftC P.action g (n+2) ((P.coord _).symm (m.high _ x.val)) =
    (P.coord _).symm (m.high _ (a • x.val))
  apply (P.coord (n+2)).injective
  rw [P.equivariant,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,map_smul]
end NatRead
end IndexGeometry.TOP08.TubeCenterImages
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology P202.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace M] {b : Y}
open JointTopology.CellChains JointTopology.CellComparison
open KTheoryFoundations.RelativeObstructionStages
open Motion
section
variable [CWStructure M] [CWStructure Y]

lemma preservesCells (U : Subcomplex M) (Q : Subcomplex Y) (l : C(U,Q)) (h : C(M,Y))
    (eq : ∀ z, (l z).val = h z.val) (hl : letI := subcomplexCWStructure U;
                                            letI := subcomplexCWStructure Q;
                                            IsCellular l) (hh : IsCellular h) :
    letI := subcomplexCWStructure U;
    letI := subcomplexCWStructure Q;
    letI := Cells.cwStructure l hl
    letI := Cells.cwStructure h hh
    ∀ n (c : Cell (MappingCylinder.Space l) n), ∃ d : Cell (MappingCylinder.Space h) n,
      ∀ w, embed l h (inc U) (inc Q) eq (characteristic _ n c w) = characteristic _ n d w := by
  letI := subcomplexCWStructure U;
  letI := subcomplexCWStructure Q;
  letI := Cells.cwStructure l hl
  letI := Cells.cwStructure h hh
  intro n c
  change CellLabel U Q n at c
  cases c with
  | bottom c => exact ⟨CellLabel.bottom c.val,fun _ => rfl⟩
  | top c => exact ⟨CellLabel.top c.val,fun _ => rfl⟩
  | prism c => exact ⟨CellLabel.prism c.val,fun _ => rfl⟩
end

section
variable [CWStructure X] [CWStructure Z] {r : C(X,Y)} {q : C(Z,Y)}
  [CWStructure (DeckSpec.Space r b)] [CWStructure (DeckSpec.Space q b)]
  {A : Subcomplex X} {B : Subcomplex Z} {s : Choices r b A} {t : Choices q b B}
  {ω : Orient} (P : Frame r b A ω s) (Q : Frame q b B ω t)
  (i : C(X,Z)) (hi : ∀ x, q (i x) = r x)

include P Q in
lemma liftCells (cells : ∀ n (c : Cell X n), ∃ d : Cell Z n,
      ∀ w, i (characteristic _ n c w) = characteristic _ n d w) :
    ∃ F : CellularMap (DeckSpec.Space r b) (DeckSpec.Space q b),
      F.map = includeCover r q b i hi := by
  let F := includeCover r q b i hi
  refine ⟨⟨F,?_⟩,rfl⟩
  intro n z hz
  obtain ⟨m,h,hd⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨d,w,rfl⟩ := Set.mem_iUnion.mp hd
  obtain ⟨l,rfl⟩ := (P.allCells m).surjective d
  obtain ⟨c,hc⟩ := l.property
  obtain ⟨d,he⟩ := cells m c
  let v : HCellCover.Spec.Lifts (DeckSpec.projection q b) m :=
    ⟨F.comp l.val,d,fun z => (congrArg i (hc z)).trans (he z)⟩
  refine Set.mem_iUnion₂.mpr ⟨m,h,Set.mem_iUnion.mpr ⟨Q.allCells m v,w,?_⟩⟩
  unfold interiorMap
  rw [Q.charts,P.charts]
  rfl

lemma genPush (F : CellularMap (DeckSpec.Space r b) (DeckSpec.Space q b))
    (h : Set.MapsTo F.map P.B.carrier Q.B.carrier)
    {n : ℕ} (a : Rows b A n →ₗ[ℤ[Pi1 Y b]] Rows b B n)
    (ha : ∀ x, a (P.coord n x) = Q.coord n (layerPush P.B Q.B F h n x))
    (c : RelCell A n) (d : RelCell B n)
    (cd : ∀ z, F.map ((s n c).val z) = (t n d).val z) :
    a (Finsupp.single c 1) = Finsupp.single d 1 := by
  rw [← P.gen n c,ha]
  refine (congrArg (Q.coord n) (DeckChains.push_disk _ _ F h
    (P.idx n ⟨c,s n c⟩) (Q.idx n ⟨d,t n d⟩) ?_ (ω n))).trans (Q.gen n d)
  intro z
  rw [P.chart,Q.chart]
  exact cd z
end
end IndexGeometry.TOP08.TubeCenterImages
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology P202.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace M] {b : Y}
open JointTopology.CellComparison Motion NatRead

section
variable {G : Type} [Group G] {U K R : Arrow G}
  {d : Diagram U K R} {p : Seq U.ker K.ker R.ker}

def inclusion (p : Seq U.ker K.ker R.ker) (i : ℤ) :=
  (p.e i).toLinearMap ∘ₗ LinearMap.inl ℤ[G] (U.ker.V i) (R.ker.V i)

lemma blockExt (ind : Induced d p) (n : ℕ)
    {V : Type} [AddCommGroup V] [Module ℤ[G] V]
    (a : U.ker.V n →ₗ[ℤ[G]] V) (c : K.ker.V n →ₗ[ℤ[G]] V)
    (hs : ∀ j, a (U.model.e n (0,Pi.single j 1)) =
      c (K.model.e n (0,d.src.e n (Pi.single j 1,0))))
    (ht : ∀ j, a (U.model.e n (Pi.single j 1,0)) =
      c (K.model.e n (d.dst.e (n+1) (Pi.single j 1,0),0))) (x) :
    a x = c (p.e n (x,0)) := by
  let L := a ∘ₗ (U.model.e n).toLinearMap
  let D := c ∘ₗ (p.e n).toLinearMap ∘ₗ LinearMap.inl _ _ _ ∘ₗ (U.model.e n).toLinearMap
  have e (y z) : D (y,z) = c (K.model.e n (d.dst.e (n+1) (y,0),d.src.e n (z,0))) := by
    have eq := ind n y z 0 0
    rw [show R.model.e n (0,0) = 0 from map_zero _] at eq
    exact congrArg c eq
  have fst : L ∘ₗ LinearMap.inl _ _ _ = D ∘ₗ LinearMap.inl _ _ _ := by
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    rw [Pi.basisFun_apply]
    change L (_,0) = D (_,0)
    rw [e,show d.src.e n (0,0) = 0 from map_zero _]
    exact ht j
  have snd : L ∘ₗ LinearMap.inr _ _ _ = D ∘ₗ LinearMap.inr _ _ _ := by
    apply (Pi.basisFun ℤ[G] _).ext
    intro j
    rw [Pi.basisFun_apply]
    change L (0,_) = D (0,_)
    rw [e,show d.dst.e (n+1) (0,0) = 0 from map_zero _]
    exact hs j
  obtain ⟨⟨y,z⟩,rfl⟩ := (U.model.e n).surjective x
  change L (y,z) = D (y,z)
  rw [show (y,z) = (y,0) + (0,z) by simp,map_add,map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun fst y) (DFunLike.congr_fun snd z)
end

section
variable [CWStructure X] [CWStructure Z] [CWStructure M] [CWStructure Y]
  {l : C(X,Z)} {h : C(M,Y)} {i : C(X,M)} {j : C(Z,Y)}
  (eq : ∀ z, j (l z) = h (i z))
  {ω : Orient} {U K D : Marked M b}

set_option maxHeartbeats 4000000 in
lemma recordPush (hl : IsCellular l) (hh : IsCellular h) (d : Triangle U K D)
    {p : Seq U.ker K.ker D.ker} (ind : Induced d.toDiagram p) :
    letI := Cells.cwStructure l hl
    letI := Cells.cwStructure h hh
    let r := j.comp (retract l)
    let q := (ContinuousMap.id Y).comp (retract h)
    ∀ {s : Choices r b (bottomSubcomplex l hl)}
      {t : Choices q b (bottomSubcomplex h hh)}
      [CWStructure (DeckSpec.Space r b)] [CWStructure (DeckSpec.Space q b)]
      {P : Frame r b _ η s} {Q : Frame q b _ η t}
      (m : RowModel P U.ker) (v : RowModel Q K.ker),
    Records hl i j ω U m → Records hh (.id M) (.id Y) ω K v →
    ∀ (F : CellularMap (DeckSpec.Space r b) (DeckSpec.Space q b))
      (hF : Set.MapsTo F.map P.B.carrier Q.B.carrier),
    (∀ z, (F.map z).val = (embed l h i j eq z.val.1,z.val.2)) →
    ∀ (n : ℕ) x, layerPush P.B Q.B F hF (n+1) (entry m n x) =
      entry v n (p.e n (x,0)) := by
  dsimp only
  let := Cells.cwStructure l hl
  let := Cells.cwStructure h hh
  intro s t _ _ P Q m v rm rv F hF hf n x
  obtain ⟨a,_,ha⟩ := DeckChains.Assembly.map_rows P Q (embed l h i j eq) F hF hf
  apply (Q.coord (n+1)).injective
  change Q.coord _ (layerPush _ _ F hF _ ((P.coord _).symm (m.high n x))) =
    Q.coord _ ((Q.coord _).symm (v.high n (p.e n (x,0))))
  rw [← ha,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  refine blockExt ind n (a (n+1) ∘ₗ (m.high n).toLinearMap) (v.high n).toLinearMap ?_ ?_ x
  · intro z
    obtain ⟨w,hw,he⟩ := (d.sources n).1 z
    obtain ⟨c,hc,ec⟩ := rm.1 n z
    obtain ⟨e,hd,ed⟩ := rv.1 n w
    have gen : a (n+1) (Finsupp.single c 1) = Finsupp.single e 1 := by
      apply genPush P Q F hF _ (ha _)
      intro u
      obtain ⟨a,ea,sa⟩ := ec u
      obtain ⟨b,eb,sb⟩ := ed u
      rw [he,← sb] at sa
      have snd := congrArg Prod.snd sa
      apply Subtype.ext
      rw [hf,ea]
      exact Prod.ext ((congrArg (fun x => cylinder h (x,(DiskCylinder.parametrization n u).2))
        (congrArg Prod.fst sa)).trans eb.symm) snd
    change a _ (m.high n _) = v.high n _
    rw [hw,hc,hd,map_zsmul,gen]
  · intro z
    obtain ⟨w,hw,he⟩ := (d.targets (n+1)).1 z
    obtain ⟨c,hc,ec⟩ := rm.2 n z
    obtain ⟨e,hd,ed⟩ := rv.2 n w
    have gen : a (n+1) (Finsupp.single c 1) = Finsupp.single e 1 := by
      apply genPush P Q F hF _ (ha _)
      intro u
      obtain ⟨a,ea,sa⟩ := ec u
      obtain ⟨b,eb,sb⟩ := ed u
      rw [he,← sb] at sa
      have snd := congrArg Prod.snd sa
      apply Subtype.ext
      rw [hf,ea]
      exact Prod.ext ((congrArg (top h) (congrArg Prod.fst sa)).trans eb.symm) snd
    change a _ (m.high n _) = v.high n _
    erw [hw,hc,hd,map_zsmul,gen]
end
end IndexGeometry.TOP08.TubeCenterImages
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology P202.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace M] {b : Y}
open JointTopology.CellChains JointTopology.CellComparison Motion NatRead
open KTheoryFoundations.RelativeObstructionStages CategoryTheory HDiskClass.Spec
open P202Specs.RelativeFundamentalClass
section
variable {r : C(X,Y)} {q : C(Z,Y)} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module ℤ[Pi1 Y b] V]

def Good (r : C(X,Y)) (q : C(Z,Y)) (i : C(X,Z)) (hi : ∀ x, q (i x) = r x)
    (b : Y) (n : ℕ) {V : Type} [AddCommGroup V] [Module ℤ[Pi1 Y b] V]
    (S : Submodule ℤ[Pi1 Y b] V) (A : Set X) (B : Set Z) : Prop :=
  let U := boundaryPair _ ((projMap r b) ⁻¹' A)
  let K := boundaryPair _ ((projMap q b) ⁻¹' B)
  ∃ cmp : V ≃+ (R (n+2)).obj K,
    (∀ (g : Pi1 Y b) z, cmp (MonoidAlgebra.single g (1 : ℤ) • z) =
      (R (n+2)).map (show K ⟶ K from
        ⟨TopCat.ofHom (DeckChains.moving q b g),fun _ h => h⟩) (cmp z)) ∧
    ∀ (ab : Set.MapsTo i A B) (z : (R (n+2)).obj U),
      cmp.symm ((R (n+2)).map (show U ⟶ K from
        ⟨TopCat.ofHom (includeCover r q b i hi),fun _ h => ab h⟩) z) ∈ S

lemma changeSets (i : C(X,Z)) (hi : ∀ x, q (i x) = r x)
    (S : Submodule ℤ[Pi1 Y b] V) (A : Set X) (B : Set Z)
    (U : Set (DeckSpec.Space r b)) (K : Set (DeckSpec.Space q b))
    (hu : U = (projMap r b) ⁻¹' A) (hk : K = (projMap q b) ⁻¹' B)
    (cmp : V ≃+ (R (n+2)).obj (boundaryPair _ K))
    (D : Pi1 Y b → C(DeckSpec.Space q b,DeckSpec.Space q b))
    (d : ∀ g, Set.MapsTo (D g) K K) (ed : ∀ g, D g = DeckChains.moving q b g)
    (e : ∀ (g : Pi1 Y b) z, cmp (MonoidAlgebra.single g (1 : ℤ) • z) =
      (R (n+2)).map (show boundaryPair _ K ⟶ boundaryPair _ K from
        ⟨TopCat.ofHom (D g),d g⟩) (cmp z))
    (F : C(DeckSpec.Space r b,DeckSpec.Space q b)) (hf : Set.MapsTo F U K)
    (ef : F = includeCover r q b i hi)
    (hmem : ∀ z, cmp.symm ((R (n+2)).map (show boundaryPair _ U ⟶ boundaryPair _ K from
        ⟨TopCat.ofHom F,hf⟩) z) ∈ S) :
    Good r q i hi b n S A B := by
  subst U K F
  have eq : D = DeckChains.moving q b := funext ed
  subst D
  exact ⟨cmp,e,fun _ => hmem⟩
end

section
variable [CWStructure X] [CWStructure Z] {r : C(X,Y)} {q : C(Z,Y)}
  [CWStructure (DeckSpec.Space r b)] [CWStructure (DeckSpec.Space q b)]
  {A : Subcomplex X} {B : Subcomplex Z} {s : Choices r b A} {t : Choices q b B}
  {P : Frame r b A η s} {Q : Frame q b B η t}
  {U K D : Marked M b} {m n : ℕ}

theorem goodOfPush (i : C(X,Z)) (hi : ∀ x, q (i x) = r x)
    (ab : Set.MapsTo i A.carrier B.carrier)
    (d : Triangle U K D) {p : Seq U.ker K.ker D.ker} (ind : Induced d.toDiagram p)
    (u : RowModel P U.ker) (v : RowModel Q K.ker)
    (F : CellularMap (DeckSpec.Space r b) (DeckSpec.Space q b))
    (ef : F.map = includeCover r q b i hi)
    (he : ∀ (hF : Set.MapsTo F.map P.B.carrier Q.B.carrier) x,
      layerPush P.B Q.B F hF (n+2) (entry u (n+1) x) =
        entry v (n+1) (p.e (n+1) (x,0)))
    {c : Fin m → U.src.V (↑(n+1 : ℕ))}
    (h : ∀ j, out U.src (↑(n+1 : ℕ)) (c j) = 0) (k : ∀ j, U.chain.app (↑(n+1 : ℕ)) (c j) = 0)
    (red : TubeLocalKernelsSpec.Reduction U.toArrow (n+1) c) :
    Good r q i hi b n (centreSpan d.toDiagram c h k) A.carrier B.carrier := by
  have hF : Set.MapsTo F.map P.B.carrier Q.B.carrier := by
    rw [ef,P.carrier,Q.carrier]
    exact fun _ hz => ab hz
  refine changeSets i hi _ _ _ P.B.carrier Q.B.carrier P.carrier Q.carrier
    (iso v n) (fun g => (Q.action.act g).map) Q.action.stable
    (fun g => ContinuousMap.ext (Q.acts g)) (equivariant v n) F.map hF ef ?_
  intro z
  obtain ⟨x,rfl⟩ := (iso u n).surjective z
  obtain ⟨x,rfl⟩ := (LinearMap.range (intoCycles U.ker (n+1))).mkQ_surjective x
  let y : cycles K.ker (n+1) := ⟨p.e (n+1) (x.val,0), by
    apply (out_zero K.ker n _).mpr
    rw [p.inc,(out_zero _ _ _).mp x.property]
    exact map_zero _⟩
  have hy := push u v n F hF x y (he hF x.val)
  change (iso v n).symm ((R (n+2)).map (onTotal P.B Q.B F hF)
    (iso u n (Submodule.Quotient.mk x))) ∈ _
  rw [← hy,AddEquiv.symm_apply_apply]
  exact localImage d.toDiagram ind h k red y x rfl
end
end IndexGeometry.TOP08.TubeCenterImages
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology P202.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace M] {b : Y}
open JointTopology.CellChains Motion NatRead
open KTheoryFoundations.RelativeObstructionStages CategoryTheory HDiskClass.Spec
open P202Specs.RelativeFundamentalClass
section

variable [CWStructure X] [CWStructure Z] [CWStructure Y] [CWStructure M]
  {ω : Orient} {U K D : Marked M b} {m n : ℕ}

def HasRows (l : C(X,Z)) (hl : IsCellular l) (i : C(X,M)) (j : C(Z,Y)) (ω : Orient)
    (U : Marked M b) : Prop :=
  letI := Cells.cwStructure l hl
  let J := bottomSubcomplex l hl
  ∃ (s : Choices (j.comp (retract l)) b J)
      (_ : CWStructure (DeckSpec.Space (j.comp (retract l)) b))
      (P : Frame (j.comp (retract l)) b J η s) (u : RowModel P U.ker),
      Records hl i j ω U u

theorem both (A : Subcomplex M) (B : Subcomplex Y) (l : C(A,B)) (h : C(M,Y))
    (eq : ∀ x, (l x).val = h x.val) (d : Triangle U K D)
    {c : Fin m → U.src.V (↑(n+1 : ℕ))}
    (hc : ∀ j, out U.src (↑(n+1 : ℕ)) (c j) = 0) (kc : ∀ j, U.chain.app (↑(n+1 : ℕ)) (c j) = 0)
    (red : TubeLocalKernelsSpec.Reduction U.toArrow (n+1) c) :
    letI := subcomplexCWStructure A
    letI := subcomplexCWStructure B
    ∀ (hl : IsCellular l) (hh : IsCellular h),
    HasRows l hl (inc A) (inc B) ω U → HasRows h hh (.id M) (.id Y) ω K →
    Good ((inc B).comp (retract l)) (retract h) (embed l h (inc A) (inc B) eq)
      (retractEmbed l h (inc A) (inc B) eq) b n (centreSpan d.toDiagram c hc kc)
      (Set.range (bottom l)) (Set.range (bottom h)) := by
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  intro hl hh hu hv
  let := Cells.cwStructure l hl
  let := Cells.cwStructure h hh
  obtain ⟨s,C,P,u,ru⟩ := hu
  obtain ⟨t,E,Q,v,rv⟩ := hv
  let f := embed l h (inc A) (inc B) eq
  let r := (inc B).comp (retract l)
  let q := (ContinuousMap.id Y).comp (retract h)
  have e : ∀ x, q (f x) = r x := retractEmbed l h (inc A) (inc B) eq
  obtain ⟨F,hF⟩ := liftCells P Q f e (preservesCells A B l h eq hl hh)
  obtain ⟨p,hp⟩ := Kernel.sequencesProof d.src d.dst U.chain K.chain D.chain d.left d.right
    U.model K.model D.model
  have ab : Set.MapsTo f (bottomSubcomplex l hl).carrier (bottomSubcomplex h hh).carrier := by
    rw [bottomSubcomplex_carrier,bottomSubcomplex_carrier]
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  have good := goodOfPush f e ab d (p := p) hp u v F hF
    (fun h₁ => recordPush (i := inc A) (j := inc B) eq hl hh d hp u v ru rv F h₁
      (by rw [hF]; exact fun _ => rfl) (n+1)) hc kc red
  rw [bottomSubcomplex_carrier,bottomSubcomplex_carrier] at good
  exact good
end
end IndexGeometry.TOP08.TubeCenterImages
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology P202.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace M] {b : Y}

open HDiskClass.Spec Motion
open private weakOf bottomHomeo simpleBottom from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators

lemma comparisonBijective {f : C(M,X)} {h : C(M,Y)} (j : ContinuousMap.HomotopyEquiv X Y)
    (H : (j.toFun.comp f).Homotopy h) (x : M) (n : ℕ)
    (s : Set.MapsTo (compare H) (Set.range (bottom f)) (Set.range (bottom h)))
    (y : Set.range (bottom h)) (hy : y.val = bottom h x) :
    Function.Bijective (induced n (compare H) s (x := base f x) (y := y)
      ((compare_bottom H x).trans hy.symm)) := by
  apply HRelWeak.comparison
  · apply (HWeakLaws.twoOfThree (top f) (compare H)).2.2 (weakOf (retractEquivalence f).symm)
    exact (HWeakLaws.twoOfThree j.toFun (top h)).1 (weakOf j)
      (weakOf (retractEquivalence h).symm)
  · let e := (bottomHomeo f).symm.trans (bottomHomeo h)
    have he : HRelWeak.Spec.restriction (compare H) s = e.toHomotopyEquiv.toFun := by
      apply ContinuousMap.ext
      rintro ⟨_,u,rfl⟩
      apply Subtype.ext
      change compare H (bottom f u) = bottom h ((bottomHomeo f).symm (bottomHomeo f u))
      rw [Homeomorph.symm_apply_apply,compare_bottom]
    rw [he]
    exact weakOf _

variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℤ[G] W]
  {m n : ℕ} {f : C(M,X)} {x : M} {h : C(M,Y)}
  {V : Type} [AddCommGroup V] [Module ℤ[Pi1 Y b] V]
  {Z' : Type} [TopologicalSpace Z']

set_option maxHeartbeats 4000000 in
theorem conclude [CWStructure M] [PathConnectedSpace M] [CWStructure Y] [ConnectedSpace Y]
    [L : Group (relativePi (n+1) _ (base f x))]
    (hl : laws L) (e : relativePi (n+1) _ (base f x) ≃ W)
    (add : ∀ a b, e (a*b) = e a + e b)
    (φ : Pi1 M x → G) (surj : Function.Surjective φ)
    (act : ∀ (p : Path x x) (a b : relativeCube (n+1) _ (base f x)), along p a b →
      e (cls a) = MonoidAlgebra.single (φ (loopClass p)) (1 : ℤ) • e (cls b))
    (a : Fin m → relativeCube (n+1) _ (base f x))
    (span : Submodule.span ℤ[G] (Set.range fun i => e (cls (a i))) = ⊤)
    (j : ContinuousMap.HomotopyEquiv X Y) (H : (j.toFun.comp f).Homotopy h)
    (cell : IsCellular h) (bi : Function.Bijective (inducedAt f x))
    (conn : relativeConnected (n+1) (Set.range (bottom f)))
    (r : C(Z,Y)) (i : C(Z,MappingCylinder.Space h))
    (hi : ∀ z, retract h (i z) = r z) (A : Set Z)
    (ab : Set.MapsTo i A (Set.range (bottom h)))
    (S : Submodule ℤ[Pi1 Y b] V)
    (good : Good r (retract h) i hi b n S A (Set.range (bottom h)))
    (geom : ∀ t, ∃ v : C(HMarkedDisk.Spec.Box (n+1),Z),
      Set.MapsTo v (Jset (n+1)) A ∧
      ((compare H).comp (a t).val).HomotopicWith (i.comp v)
        (fun g => Set.MapsTo g (Jset (n+1)) (Set.range (bottom h)))) :
    S = ⊤ := by
  let := (Covering.cw Y).2.1
  obtain ⟨hi',hc⟩ := movedConnectivity j h H bi conn
  let := Cells.cwStructure h cell
  have canon := (Covering.cw Y).2.2.2 b
  let : SimplyConnectedSpace (HCover.Spec.Total b) := canon.1
  obtain ⟨hp,F,_⟩ := Covering.transport (retractEquivalence h) _ canon.2.1.1
  let : SimplyConnectedSpace (DeckSpec.Space (retract h) b) := F.simplyConnectedSpace
  let B := Set.range (bottom h)
  let p := projMap (retract h) b
  let : SimplyConnectedSpace (p ⁻¹' B : Set _) := simpleBottom h x b hi' hp
  obtain ⟨z,hz⟩ := hp.1 (bottom h x)
  let w : (p ⁻¹' B : Set _) := ⟨z,x,hz.symm⟩
  have s : Set.MapsTo (compare H) (Set.range (bottom f)) B := by
    rintro _ ⟨y,rfl⟩
    exact ⟨y,(compare_bottom H y).symm⟩
  obtain ⟨cmp,decks,mem⟩ := good
  obtain ⟨cw,_⟩ := DeckChains.frames (retract h) b canon.2.1.1
  let := C1_6.cwGenerated (DeckSpec.Space (retract h) b)
  refine coverCriterion (r := retract h) hl e add φ surj act a span hp w hc (compare H) s
    ((compare_bottom H x).trans hz.symm)
    (comparisonBijective j H x (n+1) s (imagePoint p w) hz) cmp decks S ?_
  intro v _ t
  let disk : relativeCube (n+1) B (imagePoint p w) :=
    ⟨(compare H).comp (a t).val,admissible_comp (compare H) s
      ((compare_bottom H x).trans hz.symm) (a t).property⟩
  obtain ⟨u,hu⟩ := liftCube (p := p) (covering_to_library hp) w disk
  obtain ⟨d,hd,hD⟩ := geom t
  change p.comp u.val = (compare H).comp (a t).val at hu
  rw [← hu] at hD
  obtain ⟨m,hm⟩ := liftFactor (s := retract h) hi ab (covering_to_library hp) u d hd hD
  refine ⟨u,hu,?_⟩
  rw [hm,ModuleCat.comp_apply]
  exact mem ab _
end IndexGeometry.TOP08.TubeCenterImages
end

noncomputable section
namespace IndexGeometry.TOP08.TubeCenterImages
open SimpleMaps KernelSpec KernelGeneratorsSpec DeckSpec TubeSpec
open JointTopology.Homotopy HRel.Spec C1_2.Spec P202.Topology.MappingCylinder
open P202.Cellular P202Specs.Topology P202.Topology
open scoped MonoidAlgebra
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
open KTheoryFoundations.EquivariantPrismChainsSpec GeometryRows
open TubeModelsSpec KernelGenerators
variable {X Y Z M : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace M] {b : Y}
open KTheoryFoundations.RelativeObstructionStages Motion
open IndexGeometry.GEO12 NormalMapSpec CoreSpec TubeAdaptedSpec

set_option maxHeartbeats 4600000 in
theorem assembly (models : ∀ {X Z M Y : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace M] [TopologicalSpace Y] [CWStructure X] [CWStructure Z]
    [CWStructure Y] [ConnectedSpace Y] {b : Y} {f : C(X,Z)} {p : C(Z,Y)}
    {i : C(X,M)} {ω : Orient} {T : Marked M b},
    ∀ hf : IsCellular f, Real ω i p f (emptySubcomplex X) (emptySubcomplex Z) T →
    HasRows f hf i p ω T) : TubeCenterImagesSpec.centerImages := by
  intro X _ _ _ ξ n k hk P _ x hc bi V _ v bv y K e L
  let := L
  intro laws add act m d a c t hd span rep l D E A Y _ _ _ _ R B Q j r z transport
    q paths g H _ _ atQ follows b T
  let := A.pair.cw
  intro C
  refine ⟨adaptedVanishing A R B Q j r z transport P.f x bi hc g H b T,?_⟩
  apply ofSpan T.data.first.toDiagram C.cycle C.closed C.killed
  let := subcomplexCWStructure A.U
  let := subcomplexCWStructure Q
  obtain ⟨f,hf,real⟩ := T.data.tubes
  have good := both (ω := T.data.ω) A.U Q f T.h hf T.data.first C.closed C.killed C.simple
    real.1 T.data.total.1 (models real.1 real) (models T.data.total.1 T.data.total)
  obtain ⟨_,_,_,_,hj,⟨hr,_⟩,_⟩ := transport
  have eq : r.comp j = ContinuousMap.id X := ContinuousMap.ext hj
  let J : ContinuousMap.HomotopyEquiv X Y := ⟨j,r,by rw [eq],⟨hr.symm⟩⟩
  let i := embed f T.h (inc A.U) (inc Q) hf
  have ab : Set.MapsTo i (Set.range (bottom f)) (Set.range (bottom T.h)) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨u.val,rfl⟩
  refine conclude laws e add (fun p => inducedAt v.toFun (P.f x) (inducedAt P.f x p))
    (bv.2.comp bi.2) act a span J (H.trans T.H) T.data.total.1 bi hc _
    i (retractEmbed f T.h (inc A.U) (inc Q) hf) _ ab _ good ?_
  intro u
  have mem (w) : core (P := P) (t u) w ∈ A.U.carrier := by
    rw [A.tube_eq]
    exact ⟨(u,zeroFace _ w),rfl⟩
  let α : C(CoreSpec.Sphere (k+1),A.U) :=
    ⟨fun w => ⟨_,mem w⟩,(core (P := P) (t u)).continuous.subtype_mk _⟩
  exact factor (D := TopCat.of Y) (E u) (paths u) H T.H
    (fun s => T.fixed s u) (atQ u) (follows u) hd (rep u)
    f (inc A.U) (inc Q) Subtype.val_injective hf α (fun _ => rfl)
end IndexGeometry.TOP08.TubeCenterImages
end


namespace IndexGeometry.TOP08.TubeCenterImages

theorem centerImages : TubeCenterImagesSpec.centerImages := by
  apply assembly
  intro X Z M Y _ _ _ _ _ _ _ _ b f p i ω T hf h
  exact markedRows hf h

end IndexGeometry.TOP08.TubeCenterImages
