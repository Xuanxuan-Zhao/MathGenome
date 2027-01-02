import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_3
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelGenerators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Hurewicz
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellChains

noncomputable section
namespace IndexGeometry.TOP08.KernelGenerators
open SimpleMaps KernelGeneratorsSpec P202Specs.Topology
open JointTopology.Homotopy HRel.Spec C1_2.Spec
open scoped MonoidAlgebra unitInterval
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {G : Type u} [Group G]

private theorem step (K : Chains G) (i : ℤ)
    [Module.Projective ℤ[G] (cycles K i)] (h : Subsingleton (homology K i)) :
    Module.Projective ℤ[G] (cycles K (i+1)) ∧ Module.Finite ℤ[G] (cycles K (i+1)) := by
  let d := intoCycles K i
  obtain ⟨s,hs⟩ := d.exists_rightInverse_of_surjective
    (Submodule.Quotient.subsingleton_iff.mp h)
  have sect (x) : d (s x) = x := DFunLike.congr_fun hs x
  have hz (x : K.V (i+1)) : x ∈ cycles K (i+1) ↔ d x = 0 := by
    rw [cycles, LinearMap.mem_ker, out_zero]
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  let r := (LinearMap.id - s.comp d).codRestrict (cycles K (i+1)) (fun x => by
    apply (hz _).2
    change d (x - s (d x)) = 0
    rw [map_sub,sect,sub_self])
  have ret (z : cycles K (i+1)) : r z.val = z := by
    apply Subtype.ext
    change z.val - s (d z.val) = z.val
    rw [(hz _).1 z.property,map_zero,sub_zero]
  exact ⟨Module.Projective.of_split (cycles K (i+1)).subtype r (LinearMap.ext ret),
    Module.Finite.of_surjective r (fun z => ⟨_,ret z⟩)⟩

theorem splitting : KernelGeneratorsSpec.splitting.{u} := by
  intro G _ K i h
  obtain ⟨l,_,hb⟩ := K.bounded
  have aux (j : ℤ) (hj : min i (l-1) ≤ j) (hi : j ≤ i) :
      Module.Projective ℤ[G] (cycles K j) ∧ Module.Finite ℤ[G] (cycles K j) := by
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, j = min i (l-1) + m := ⟨(j - min i (l-1)).toNat,by omega⟩
    clear hj
    induction m with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      let : IsEmpty (Fin (K.r (min i (l-1)))) := by rw [hb _ (by omega)]; infer_instance
      let : Subsingleton (K.V (min i (l-1))) :=
        inferInstanceAs (Subsingleton (Fin (K.r (min i (l-1))) → ℤ[G]))
      exact ⟨inferInstance,inferInstance⟩
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have := (ih (by omega)).1
      exact step K _ (h _ (by omega))
  obtain ⟨hp,hf⟩ := aux i (min_le_left _ _) le_rfl
  exact ⟨hp,hf,inferInstance⟩

variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
  {p : C(E,X)} {A : Set X}

abbrev imagePoint (p : C(E,X)) {A : Set X} (x : (p ⁻¹' A : Set E)) : A :=
  ⟨p x.val,x.property⟩

theorem liftCube (hp : IsCoveringMap p) (x : (p ⁻¹' A : Set E)) {n : ℕ}
    (a : relativeCube n A (imagePoint p x)) :
    ∃ b : relativeCube n _ x, p.comp b.val = a.val := by
    let F : C(I × UnitCube n,X) := a.val.comp ⟨Prod.swap,continuous_swap⟩
    let c := ContinuousMap.const (UnitCube n) x.val
    have h0 (z) : F (0,z) = p (c z) := a.property.1 _ (Or.inr rfl)
    let L := hp.liftHomotopy F c h0
    have lift (t z) : p (L (t,z)) = a.val (z,t) := congrFun (hp.liftHomotopy_lifts F c h0) (t,z)
    let b : C(UnitCube n × I,E) := L.comp ⟨Prod.swap,continuous_swap⟩
    have hb : admissible n _ x b := by
      constructor
      · rintro ⟨z,t⟩ (hz|ht)
        · refine (hp.const_of_comp (g := fun s : I => L (s,z))
            (L.continuous.comp (continuous_id.prodMk continuous_const)) ?_ t 0).trans
            (hp.liftHomotopy_zero F c h0 z)
          intro i j
          exact ((lift i z).trans (a.property.1 _ (Or.inl hz))).trans
            ((lift j z).trans (a.property.1 _ (Or.inl hz))).symm
        · change t = 0 at ht
          subst t
          exact hp.liftHomotopy_zero F c h0 z
      · rintro ⟨z,t⟩ hz
        change p (L (t,z)) ∈ A
        rw [lift]
        exact a.property.2 hz
    exact ⟨⟨b,hb⟩,ContinuousMap.ext fun z => lift z.2 z.1⟩

theorem relativeLift (hp : IsCoveringMap p) (x : (p ⁻¹' A : Set E)) (n : ℕ) :
    Function.Bijective (induced n p (Set.mapsTo_preimage p A) (x := x)
      (y := (⟨p x.val,x.property⟩ : A)) rfl) := by
  constructor
  · refine Quotient.ind₂ ?_
    intro a b he
    obtain ⟨H⟩ := Quotient.exact he
    let F : C(I × (UnitCube n × I),X) := H.toHomotopy.toContinuousMap
    have h0 (z) : F (0,z) = p (a.val z) := H.apply_zero z
    let L := hp.liftHomotopy F a.val h0
    have lift (t z) : p (L (t,z)) = F (t,z) := congrFun (hp.liftHomotopy_lifts F a.val h0) (t,z)
    have zero (z) : L (0,z) = a.val z := hp.liftHomotopy_zero F a.val h0 z
    have fixed (t : I) (z) (hz : z ∈ J n) : L (t,z) = x.val := by
      refine (hp.const_of_comp (g := fun s : I => L (s,z))
        (L.continuous.comp (continuous_id.prodMk continuous_const)) ?_ t 0).trans
        ((zero z).trans (a.property.1 z hz))
      intro i j
      exact (lift i z).trans (((H.prop i).1 z hz).trans
        ((lift j z).trans ((H.prop j).1 z hz)).symm)
    have one : (fun z => L (1,z)) = b.val := by
      refine hp.eq_of_comp_eq (L.continuous.comp (continuous_const.prodMk continuous_id))
        b.val.continuous (funext fun z => (lift 1 z).trans (H.apply_one z)) (0,0) ?_
      exact (fixed _ _ (Or.inr rfl)).trans (b.property.1 _ (Or.inr rfl)).symm
    apply Quotient.sound
    refine ⟨⟨⟨L,zero,congrFun one⟩,fun t => ⟨fixed t,?_⟩⟩⟩
    intro z hz
    change p (L (t,z)) ∈ A
    rw [lift]
    exact (H.prop t).2 hz
  · refine Quotient.ind ?_
    intro a
    obtain ⟨b,hb⟩ := liftCube hp x a
    exact ⟨cls b, congrArg (Quotient.mk _) (Subtype.ext hb)⟩

theorem coverIso : KernelGeneratorsSpec.coverIso.{u} := by
  intro X E _ _ _ _ p hp A _ x n hc h hr
  refine ⟨relativeLift hp x _,hr n E _ x (fun a b => PathConnectedSpace.joined a b)
    (fun a => (higherPiOneEquiv a).injective.subsingleton) ?_⟩
  refine ⟨fun z => ⟨x,PathConnectedSpace.joined z x.val⟩,fun j hj a => ?_⟩
  let := hc.2 j hj ⟨p a.val,a.property⟩
  exact (relativeLift hp a j).1.subsingleton

open CategoryTheory HDiskClass.Spec P202Specs.RelativeFundamentalClass

/-- If the lifted marked point ends at d x then the terminal disk
lift is the d-translate of the based lift. -/
theorem movingDisk (hp : IsCoveringMap p) (x : (p ⁻¹' A : Set E)) {n : ℕ}
    (a b : relativeCube n A (imagePoint p x)) (u v : relativeCube n _ x)
    (hu : p.comp u.val = a.val) (hv : p.comp v.val = b.val)
    (d : C(E,E)) (hd : ∀ z, p (d z) = p z)
    (hdA : Set.MapsTo d (p ⁻¹' A) (p ⁻¹' A))
    (γ : Path x.val (d x.val)) (H : a.val.Homotopy b.val)
    (marked : ∀ t z, z ∈ J n → H (t,z) = p (γ t))
    (rim : ∀ t z, z ∈ J n ∪ T n → H (t,z) ∈ A) (i : ℕ) :
    (R i).map (rep u) = (R i).map (rep v) ≫ (R i).map
      (show boundaryPair E (p ⁻¹' A) ⟶ boundaryPair E (p ⁻¹' A) from
        ⟨TopCat.ofHom d, hdA⟩) := by
  let F := H.toContinuousMap
  have h0 (z) : F (0,z) = p (u.val z) :=
    (H.apply_zero z).trans (DFunLike.congr_fun hu z).symm
  let L := hp.liftHomotopy F u.val h0
  have lift (t z) : p (L (t,z)) = H (t,z) := congrFun (hp.liftHomotopy_lifts F u.val h0) (t,z)
  have zero (z) : L (0,z) = u.val z := hp.liftHomotopy_zero F u.val h0 z
  have start : (fun t => L (t,(0,0))) = γ := by
    refine hp.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      γ.continuous (funext fun t => (lift t _).trans (marked t _ (Or.inr rfl))) 0 ?_
    exact (zero _).trans ((u.property.1 _ (Or.inr rfl)).trans γ.source.symm)
  have one : (fun z => L (1,z)) = d.comp v.val := by
    refine hp.eq_of_comp_eq (L.continuous.comp (continuous_const.prodMk continuous_id))
      (d.comp v.val).continuous (funext fun z => ?_) (0,0) ?_
    · exact (lift 1 z).trans ((H.apply_one z).trans
        ((hd _).trans (DFunLike.congr_fun hv z)).symm)
    · exact (congrFun start 1).trans (γ.target.trans
        (congrArg d (v.property.1 _ (Or.inr rfl)).symm))
  rw [← Functor.map_comp]
  apply (JointTopology.Singular.relativeHomology_conditional ℤ ℤ
    (f := rep u) (g := rep v ≫ ⟨TopCat.ofHom d,hdA⟩) ?_ (i : ℤ)).1
  refine ⟨{ toFun := fun z => L (z.1,z.2.down)
            continuous_toFun := L.continuous.comp
              (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
            map_zero_left := fun z => zero z.down
            map_one_left := fun z => congrFun one z.down }, ?_⟩
  intro t z
  change p (L (t,z.val.down)) ∈ A
  rw [lift]
  exact rim t _ z.property

/-- The integral relative Hurewicz identification downstairs, with the
monodromy formula for an arbitrary deck transformation d. -/
theorem liftedHurewicz [CompactlyGeneratedSpace E] [PathConnectedSpace E]
    (hp : IsCoveringMap p) [SimplyConnectedSpace (p ⁻¹' A : Set E)]
    (x : (p ⁻¹' A : Set E)) (n : ℕ) (hc : relativeConnected (n+1) A) :
    (∀ i : ℕ, i < n+2 → Subsingleton ((R i).obj (boundaryPair E (p ⁻¹' A)))) ∧
    ∃ (e : relativePi (n+1) A (imagePoint p x) ≃ (R (n+2)).obj (boundaryPair E (p ⁻¹' A)))
      (L : Group (relativePi (n+1) A (imagePoint p x))), letI := L
      laws L ∧ (∀ a b, e (a*b) = e a + e b) ∧
      ∀ (d : C(E,E)) (_ : ∀ z, p (d z) = p z)
        (hdA : Set.MapsTo d (p ⁻¹' A) (p ⁻¹' A)) (γ : Path x.val (d x.val))
        (a b : relativeCube (n+1) A (imagePoint p x)) (H : a.val.Homotopy b.val),
        (∀ t z, z ∈ J (n+1) → H (t,z) = p (γ t)) →
        (∀ t z, z ∈ J (n+1) ∪ T (n+1) → H (t,z) ∈ A) →
        e (cls a) = (R (n+2)).map
          (show boundaryPair E (p ⁻¹' A) ⟶ boundaryPair E (p ⁻¹' A) from
            ⟨TopCat.ofHom d, hdA⟩) (e (cls b)) := by
  obtain ⟨_,z,h,_,_,_,hf,_,ha,_,_,_,_,hr,_⟩ := TOP05.integralHurewicz.{u}
  obtain ⟨hb,hh,hv⟩ := coverIso p hp A x n hc h hr
  let l := (Equiv.ofBijective _ hb).symm
  let e := l.trans (Equiv.ofBijective _ hh)
  have lifted (a : relativeCube (n+1) A (imagePoint p x)) (b : relativeCube (n+1) _ x)
      (he : p.comp b.val = a.val) : l (cls a) = cls b :=
    l.eq_symm_apply.mp (congrArg (Quotient.mk _) (Subtype.ext he.symm))
  obtain ⟨G,hG,_⟩ := C1_2.groups E _ x n
  let := G
  let := l.group
  refine ⟨hv,e,l.group,?_,?_,?_⟩
  · intro i a b
    obtain ⟨u,hu⟩ := liftCube hp x a
    obtain ⟨v,hv⟩ := liftCube hp x b
    obtain ⟨w,hw,hm⟩ := hG i u v
    refine ⟨⟨p.comp w.val,admissible_comp p (Set.mapsTo_preimage p A) rfl w.property⟩,?_,?_⟩
    · intro s t
      rw [← hu,← hv,ContinuousMap.comp_apply, hw]
      split <;> rfl
    · change l.symm (cls w) = l.symm (l (cls a) * l (cls b))
      rw [lifted a u hu,lifted b v hv,hm]
  · intro a b
    change h n E _ x (l (l.symm (l a * l b))) = h n E _ x (l a) + h n E _ x (l b)
    rw [l.apply_symm_apply,ha n E _ x G hG]
  · intro d hd hdA γ a b H hJ hT
    obtain ⟨u,hu⟩ := liftCube hp x a
    obtain ⟨v,hv⟩ := liftCube hp x b
    let D : boundaryPair E (p ⁻¹' A) ⟶ boundaryPair E (p ⁻¹' A) := ⟨TopCat.ofHom d,hdA⟩
    change h n E _ x (l (cls a)) = (R (n+2)).map D (h n E _ x (l (cls b)))
    rw [lifted a u hu,lifted b v hv,hf,hf,movingDisk hp x a b u v hu hv d hd hdA γ H hJ hT]
    rfl

open P202.Cellular P202.Topology P202.Topology.MappingCylinder
open DeckSpec KernelSpec GeometryRows KTheoryFoundations.EquivariantPrismChainsSpec

section
variable {Z : Type u} [TopologicalSpace Z] [CWStructure X]
    {r : C(X,Z)} {b : Z} {B : Subcomplex X} {ω : ∀ n, DiskOrientation.{u} n}
    {l : Choices r b B} [CWStructure (DeckSpec.Space r b)]

structure RowModel (Q : Frame r b B ω l) (K : Chains (Pi1 Z b)) where
  neg : ∀ i, i < -1 → K.r i = 0
  low : K.V (-1) ≃ₗ[ℤ[Pi1 Z b]] Rows b B 0
  high : ∀ n : ℕ, K.V n ≃ₗ[ℤ[Pi1 Z b]] Rows b B (n+1)
  first : ∀ v, low (K.d (-1) v) = -Q.diff 0 (high 0 v)
  next : ∀ (n : ℕ) v, high n (K.d n v) = -Q.diff (n+1) (high (n+1) v)
end

set_option maxHeartbeats 4000000 in
theorem cylinderRows {Y : Type u} [TopologicalSpace Y] [CWStructure X] [CWStructure Y]
    [ConnectedSpace Y] [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : C(X,Y)) (hf : IsCellular f) (b : Y) :
    let := Cells.cwStructure f hf
    let J := bottomSubcomplex f hf
    ∃ (U V K : Chains (Pi1 Y b)) (a : SimpleMaps.Map U V), lifted f b a ∧ Nonempty (Fiber a K) ∧
      ∃ (ω : ∀ n, DiskOrientation.{u} n) (s : Choices (retract f) b J)
        (_ : CWStructure (DeckSpec.Space (retract f) b))
        (Q : Frame (retract f) b J ω s), Nonempty (RowModel Q K) := by
  let := Cells.cwStructure f hf
  let J := bottomSubcomplex f hf
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨ω,hω⟩ := DeckChains.coneCoordinates.{u}
  let A := emptySubcomplex X
  let B := emptySubcomplex Y
  obtain ⟨W,l,⟨P⟩⟩ := frameExists f b A hp ω
  obtain ⟨W',k,⟨R'⟩⟩ := frameExists (ContinuousMap.id Y) b B hp ω
  obtain ⟨U,⟨e⟩⟩ := enumerate P
  obtain ⟨V,⟨d⟩⟩ := enumerate R'
  let : CWStructure (DeckSpec.Space ((ContinuousMap.id Y).comp f) b) := W
  obtain ⟨cw,s,Q,_,_,m,E₀,F,hm,_,_,_,_,_,_,_,d₀,ds⟩ :=
    hω f hf (ContinuousMap.id Y) b A B hp
      emptySubcomplex_carrier emptySubcomplex_carrier l k P R'
  obtain ⟨a,ha⟩ := enumerateMap e d m hm.2
  obtain ⟨K,⟨c⟩⟩ := Kernel.existsFiberProof a
  have hl : lifted f b a :=
    ⟨A,B,emptySubcomplex_carrier,emptySubcomplex_carrier,ω,l,k,W,W',P,R',e,d,m,hm,ha⟩
  let : IsEmpty (Fin (U.r (-1))) := by rw [e.negative _ (by omega)]; infer_instance
  let : Unique (U.V (-1)) := inferInstanceAs (Unique (Fin (U.r (-1)) → ℤ[Pi1 Y b]))
  let lo : K.V (-1) ≃ₗ[ℤ[Pi1 Y b]] Rows b J 0 :=
    (((c.e (-1)).symm.trans LinearEquiv.prodUnique).trans
      (readRows (d.index 0)).symm).trans E₀
  let hi : ∀ n : ℕ, K.V n ≃ₗ[ℤ[Pi1 Y b]] Rows b J (n+1) := fun n =>
    ((c.e n).symm.trans (((readRows (d.index (n+1))).symm).prodCongr
        (readRows (e.index n)).symm)).trans (F n)
  have hhi (n : ℕ) y x : hi n (c.e n (y,x)) =
      F n ((readRows (d.index (n+1))).symm y,(readRows (e.index n)).symm x) := by
    simp [hi]
    rfl
  let : CWStructure (DeckSpec.Space (retract f) b) := cw
  refine ⟨U,V,K,a,hl,⟨c⟩,ω,s,cw,Q,⟨⟨?_,lo,hi,?_,?_⟩⟩⟩
  · intro i h
    obtain ⟨perm,_⟩ := c.basis i
    have ht := Fintype.card_congr perm
    simp [d.negative (i+1) (by omega),e.negative i (by omega)] at ht
    exact ht.symm
  · intro v
    obtain ⟨⟨y,x⟩,rfl⟩ := (c.e 0).surjective v
    obtain ⟨y,rfl⟩ := (readRows (b := b) (d.index 1)).surjective y
    obtain ⟨x,rfl⟩ := (readRows (b := b) (e.index 0)).surjective x
    have hlo (u v) : lo (c.e (-1) (u,v)) = E₀ ((readRows (d.index 0)).symm u) := by
      change E₀ ((readRows (d.index 0)).symm ((c.e (-1)).symm (c.e (-1) (u,v))).1) = _
      rw [LinearEquiv.symm_apply_apply]
    erw [hhi 0,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,c.bd (-1),hlo,
      enumBoundary d 0,enumApp e d m a ha 0,← map_add,map_neg,
      LinearEquiv.symm_apply_apply,map_neg,← d₀,LinearEquiv.apply_symm_apply]
  · intro n v
    obtain ⟨⟨y,x⟩,rfl⟩ := (c.e (n+1)).surjective v
    obtain ⟨y,rfl⟩ := (readRows (b := b) (d.index (n+2))).surjective y
    obtain ⟨x,rfl⟩ := (readRows (b := b) (e.index (n+1))).surjective x
    erw [hhi (n+1),LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
      c.bd n,hhi n,enumBoundary d (n+1),enumApp e d m a ha (n+1),enumBoundary e n,
      ← map_add,map_neg,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    apply (F n).symm.injective
    rw [LinearEquiv.symm_apply_apply,map_neg,ds]
    simp

/-- Pass through the integral short complex using concrete cycle
representatives. This keeps track of the comparison on each class. -/
theorem concreteComparison (K : Chains G) (i : ℤ) (S : ShortComplex (ModuleCat.{u} ℤ))
    (e : K.V i ≃+ S.X₂) (f : K.V (i+1) ≃+ S.X₁)
    (hc : ∀ x, x ∈ cycles K i ↔ S.g (e x) = 0)
    (hb : ∀ y, e (K.d i y) = - S.f (f y)) :
    ∃ a : homology K i ≃+ S.homology, ∀ (z : cycles K i) (w : S.cycles),
      S.iCycles w = e z.val → a (Submodule.Quotient.mk z) = S.homologyπ w := by
  have inj := (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  let c : cycles K i → S.cycles := fun z => S.cyclesMk (e z.val) ((hc _).mp z.property)
  have he (z) : S.iCycles (c z) = e z.val := S.i_cyclesMk _ _
  let m : cycles K i →+ S.cycles := AddMonoidHom.mk' c (by
    intro a b
    apply inj
    rw [map_add,he,he,he,Submodule.coe_add,map_add])
  let q := S.homologyπ.hom.toAddMonoidHom.comp m
  have surj : Function.Surjective q := by
    intro y
    obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance y
    obtain ⟨z,hz⟩ := e.surjective (S.iCycles w)
    have hz' : z ∈ cycles K i := by
      rw [hc,hz]
      exact congrArg (fun a : S.cycles ⟶ S.X₃ => a w) S.iCycles_g
    refine ⟨⟨z,hz'⟩,congrArg S.homologyπ (inj ?_)⟩
    exact (he ⟨z,hz'⟩).trans hz
  have hk : (LinearMap.range (intoCycles K i)).toAddSubgroup = q.ker := by
    ext z
    change (∃ b, intoCycles K i b = z) ↔ S.homologyπ (c z) = 0
    rw [P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ,he]
    constructor
    · rintro ⟨b,rfl⟩
      refine ⟨-f b,?_⟩
      rw [map_neg]
      exact (hb b).symm
    · rintro ⟨w,hw⟩
      obtain ⟨b,hb'⟩ := f.surjective (-w)
      refine ⟨b,Subtype.ext (e.injective ?_)⟩
      change e (K.d i b) = _
      rw [hb,hb',map_neg,neg_neg,hw]
  refine ⟨QuotientAddGroup.liftEquiv _ surj hk,fun z w hw => ?_⟩
  exact congrArg S.homologyπ (inj ((he z).trans hw.symm))

open JointTopology.CellChains JointTopology.CellComparison HomologicalComplex

theorem rowsToSingular [CWStructure X] {B : Subcomplex X} (a : Action G B)
    (K : Chains G) (i : ℤ) (n : ℕ)
    (e : K.V i ≃+ group B ℤ ℤ n) (f : K.V (i+1) ≃+ group B ℤ ℤ (n+1))
    (hc : ∀ x, x ∈ cycles K i ↔ (window B ℤ ℤ n).g (e x) = 0)
    (hb : ∀ y, e (K.d i y) = - JointTopology.CellChains.boundary B ℤ ℤ n (f y))
    (ha : ∀ g : G, ∀ v, e (MonoidAlgebra.single g (1 : ℤ) • v) = leftC a g n (e v)) :
    ∃ t : homology K i ≃+ (R n).obj (total B), ∀ g : G, ∀ z,
      t (MonoidAlgebra.single g (1 : ℤ) • z) =
      (R n).map (onTotal B B (a.act g) (a.stable g)) (t z) := by
  let C := complex B ℤ ℤ
  let W := window B ℤ ℤ n
  have hf : W.f = JointTopology.CellChains.boundary B ℤ ℤ n := by
    change C.d (n+1) n = _
    simp only [C, complex, ChainComplex.of_d]
  obtain ⟨u,hu⟩ := concreteComparison K i W e f hc (by rw [hf]; exact hb)
  let s := (shift B ℤ ℤ n).inv
  let v := u.trans (ShortComplex.homologyMapIso (shift B ℤ ℤ n).symm).toLinearEquiv.toAddEquiv
  have hv (z : cycles K i) (w : C.cycles n) (hw : C.iCycles n w = e z.val) :
      v (Submodule.Quotient.mk z) = C.homologyπ n w := by
    let y := W.cyclesMk (e z.val) ((hc _).mp z.property)
    have hy : W.iCycles y = e z.val := W.i_cyclesMk _ _
    have h : ShortComplex.cyclesMap s y = w := by
      apply (ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance
      change (C.sc n).iCycles (ShortComplex.cyclesMap s y) = _
      rw [← ModuleCat.comp_apply,ShortComplex.cyclesMap_i,ModuleCat.comp_apply,hy]
      exact hw.symm
    change ShortComplex.homologyMap s (u _) = _
    rw [hu z y hy,← ModuleCat.comp_apply,ShortComplex.homologyπ_naturality,
      ModuleCat.comp_apply,h]
    rfl
  obtain ⟨iso,nat⟩ := JointTopology.CellChains.comparison.{0,0,u} ℤ ℤ
  refine ⟨v.trans (iso B n).toLinearEquiv.toAddEquiv,fun g z => ?_⟩
  obtain ⟨F,hF,hN⟩ := nat B B (a.act g) (a.stable g)
  obtain ⟨z,rfl⟩ := (LinearMap.range (intoCycles K i)).mkQ_surjective z
  let w := (C.sc n).cyclesMk (e z.val) ((hc _).mp z.property)
  have hw : C.iCycles n w = e z.val := (C.sc n).i_cyclesMk _ _
  let r := MonoidAlgebra.single g (1 : ℤ)
  have hw' : C.iCycles n (cyclesMap F n w) = e (r • z.val) := by
    rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,hw,hF]
    exact (ha g _).symm
  change (iso B n).hom (v (Submodule.Quotient.mk (r • z))) =
    (R n).map (onTotal B B (a.act g) (a.stable g)) ((iso B n).hom (v (Submodule.Quotient.mk z)))
  rw [hv _ _ hw',hv _ _ hw ]
  refine Eq.trans ?_ (congrArg (fun m : C.homology n ⟶ _ => m (C.homologyπ n w)) (hN n))
  exact congrArg (iso B n).hom
    (congrArg (fun m : C.cycles n ⟶ C.homology n => m w) (homologyπ_naturality F n).symm)

section
variable {Z : Type u} [TopologicalSpace Z] [CWStructure X]
    {r : C(X,Z)} {b : Z} {B : Subcomplex X} {ω : ∀ n, DiskOrientation.{u} n}
    {l : Choices r b B} [CWStructure (DeckSpec.Space r b)]
    {Q : Frame r b B ω l} {K : Chains (Pi1 Z b)}

private theorem rowDegree (i : ℤ) (n : ℕ)
    (e : K.V i ≃ₗ[ℤ[Pi1 Z b]] Rows b B n)
    (f : K.V (i+1) ≃ₗ[ℤ[Pi1 Z b]] Rows b B (n+1))
    (hc : ∀ x, x ∈ cycles K i ↔ (window Q.B ℤ ℤ n).g ((Q.coord n).symm (e x)) = 0)
    (hb : ∀ y, e (K.d i y) = -Q.diff n (f y)) :
    ∃ t : homology K i ≃+ (R n).obj (total Q.B), ∀ g : Pi1 Z b, ∀ z,
      t (MonoidAlgebra.single g (1 : ℤ) • z) =
      (R n).map (onTotal Q.B Q.B (Q.action.act g) (Q.action.stable g)) (t z) := by
  refine rowsToSingular Q.action K i n (e.toAddEquiv.trans (Q.coord n).symm)
    (f.toAddEquiv.trans (Q.coord (n+1)).symm) hc ?_ ?_
  · intro y
    change (Q.coord n).symm (e (K.d i y)) =
      - JointTopology.CellChains.boundary Q.B ℤ ℤ n ((Q.coord (n+1)).symm (f y))
    apply (Q.coord n).injective
    rw [AddEquiv.apply_symm_apply,hb,map_neg,← Q.boundary_eq,AddEquiv.apply_symm_apply]
  · intro g x
    change (Q.coord n).symm (e _) = leftC Q.action g n ((Q.coord n).symm (e x))
    apply (Q.coord n).injective
    rw [AddEquiv.apply_symm_apply,Q.equivariant,AddEquiv.apply_symm_apply,map_smul]

theorem rowComparison (m : RowModel Q K) (i : ℤ) (n : ℕ) (h : i+1 = n) :
    ∃ t : homology K i ≃+ (R n).obj (total Q.B), ∀ g : Pi1 Z b, ∀ z,
      t (MonoidAlgebra.single g (1 : ℤ) • z) =
      (R n).map (onTotal Q.B Q.B (Q.action.act g) (Q.action.stable g)) (t z) := by
  cases n with
  | zero =>
    obtain rfl : i = -1 := by omega
    refine rowDegree (-1) 0 m.low (m.high 0) ?_ m.first
    intro x
    let : IsEmpty (Fin (K.r (-1-1))) := by rw [m.neg _ (by omega)]; infer_instance
    constructor
    · intro _
      have zero : (window Q.B ℤ ℤ 0).g = 0 :=
        (complex Q.B ℤ ℤ).shape 0 _ (by simp)
      rw [zero]
      rfl
    · intro _
      exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  | succ j =>
    obtain rfl : i = (j : ℤ) := by omega
    refine rowDegree j (j+1) (m.high j) (m.high (j+1)) ?_ (m.next j)
    intro x
    change _ ↔ (complex Q.B ℤ ℤ).d (j+1) ((ComplexShape.down ℕ).next (j+1))
      ((Q.coord (j+1)).symm (m.high j x)) = 0
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (j+1) j by simp)]
    simp only [complex,ChainComplex.of_d]
    rw [← (Q.coord j).map_eq_zero_iff,← Q.boundary_eq,AddEquiv.apply_symm_apply]
    cases j with
    | zero =>
      change out K (-1+1) x = 0 ↔ _
      erw [out_zero,← m.low.map_eq_zero_iff,m.first,neg_eq_zero]
    | succ j =>
      change out K ((j : ℤ)+1) x = 0 ↔ _
      erw [out_zero,← (m.high j).map_eq_zero_iff,m.next,neg_eq_zero]

theorem rowVanishing (m : RowModel Q K) (n : ℕ)
    (h : ∀ i : ℕ, i < n+2 → Subsingleton ((R i).obj (total Q.B))) :
    (∀ i : ℤ, i < (n : ℤ)+1 → Subsingleton (homology K i)) ∧
    Module.Finite ℤ[Pi1 Z b] (homology K (n+1)) := by
  have aux (i : ℤ) (hi : i < (n : ℤ)+1) : Subsingleton (homology K i) := by
    by_cases hneg : i < -1
    · let : IsEmpty (Fin (K.r i)) := by rw [m.neg _ hneg]; infer_instance
      let : Subsingleton (K.V i) :=
        inferInstanceAs (Subsingleton (Fin (K.r i) → ℤ[Pi1 Z b]))
      infer_instance
    · obtain ⟨e,_⟩ := rowComparison m i (i+1).toNat (by omega)
      let := h (i+1).toNat (by omega)
      exact e.injective.subsingleton
  exact ⟨aux,(splitting K (n+1) aux).2.2⟩
end

section
variable {Y U V : Type u} [TopologicalSpace Y] [TopologicalSpace U] [TopologicalSpace V]

open private loops from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak

private lemma weakOf (e : ContinuousMap.HomotopyEquiv X Y) : HPi.Spec.weakEquivalence e.toFun :=
  HWeakLaws.ofHomotopyInverse ⟨e.invFun,e.left_inv,e.right_inv⟩

private lemma connOf [ConnectedSpace X] (e : ContinuousMap.HomotopyEquiv X Y) :
    ConnectedSpace Y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨H⟩ := e.right_inv
  refine connectedSpace_iff_connectedComponent.mpr ⟨e x,Set.eq_univ_of_forall fun y => ?_⟩
  have h : e (e.invFun y) ∈ connectedComponent (e x) :=
    e.continuous.mapsTo_connectedComponent x (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  rw [connectedComponent_eq h]
  exact pathComponent_subset_component _ (show Joined (e (e.invFun y)) y from ⟨H.evalAt y⟩)

private lemma pathOf [PathConnectedSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  exact ⟨⟨e.invFun (Classical.arbitrary Y)⟩,fun a b =>
    ⟨((H.evalAt a).symm.trans ((PathConnectedSpace.somePath (e a) (e b)).map
      e.invFun.continuous)).trans (H.evalAt b)⟩⟩

private lemma piComp {Z : Type u} [TopologicalSpace Z] {f : C(X,Y)} {g : C(Y,Z)} (x : X) :
    inducedAt (g.comp f) x = (inducedAt g (f x)).comp (inducedAt f x) :=
  P202.Topology.induced_comp (⟨f,rfl⟩ : PointedMap X Y x (f x))
    (⟨g,rfl⟩ : PointedMap Y Z (f x) (g (f x)))

private lemma piHomotopy (f g : C(X,Y)) (H : f.Homotopy g) (x : X)
    (hf : Function.Bijective (inducedAt f x)) : Function.Bijective (inducedAt g x) := by
  have eq : changeBasepoint (H.evalAt x) ∘ inducedAt g x = inducedAt f x := by
    funext a
    obtain ⟨p,rfl⟩ := P202.Topology.loopClass_surjective a
    rw [Function.comp_apply,show inducedAt g x (loopClass p) = loopClass (p.map g.continuous) from
      P202.Topology.inducedFormula _ _ _ _ (⟨g,rfl⟩ : PointedMap X Y x (g x)) p]
    exact (P202.Topology.unbasedHomotopy X Y f g H x p).symm.trans
      (P202.Topology.inducedFormula _ _ _ _ (⟨f,rfl⟩ : PointedMap X Y x (f x)) p).symm
  exact ((changeBasepoint (H.evalAt x)).bijective.of_comp_iff' _).mp (eq.symm ▸ hf)

private def bottomHomeo (f : C(X,Y)) : X ≃ₜ Set.range (bottom f) :=
  (bottom_closedEmbedding f).isEmbedding.toHomeomorph

private theorem cylinderMap (f : C(X,Y)) (g : C(U,V))
    (h : ContinuousMap.HomotopyEquiv X U) (k : ContinuousMap.HomotopyEquiv Y V)
    (H : (k.toFun.comp f).Homotopy (g.comp h.toFun)) :
    ∃ (F : C(MappingCylinder.Space f,MappingCylinder.Space g))
      (s : Set.MapsTo F (Set.range (bottom f)) (Set.range (bottom g))),
      (∀ x, F (bottom f x) = bottom g (h x)) ∧ HPi.Spec.weakEquivalence F ∧
      HPi.Spec.weakEquivalence (HRelWeak.Spec.restriction F s) := by
  let L : ((bottom g).comp h.toFun).Homotopy ((top g).comp (g.comp h.toFun)) :=
    { toFun := fun z => cylinder g (h z.2,z.1)
      continuous_toFun := (cylinder g).continuous.comp
        ((h.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun _ => rfl
      map_one_left := fun x => cylinder_one g (h x) }
  let M := L.trans ((ContinuousMap.Homotopy.refl (top g)).comp H.symm)
  let a : C(X × I,MappingCylinder.Space g) := M.toContinuousMap.comp ⟨Prod.swap,continuous_swap⟩
  let F := descend f a ((top g).comp k.toFun) (fun x => M.apply_one x)
  have fb (x) : F (bottom f x) = bottom g (h x) := M.apply_zero x
  have s : Set.MapsTo F (Set.range (bottom f)) (Set.range (bottom g)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(fb x).symm⟩
  refine ⟨F,s,fb,?_,?_⟩
  · apply (HWeakLaws.twoOfThree (top f) F).2.2 (weakOf (retractEquivalence f).symm)
    exact (HWeakLaws.twoOfThree k.toFun (top g)).1 (weakOf k)
      (weakOf (retractEquivalence g).symm)
  · let D := (bottomHomeo f).symm.toHomotopyEquiv.trans
      (h.trans (bottomHomeo g).toHomotopyEquiv)
    have hd : HRelWeak.Spec.restriction F s = D.toFun := by
      apply ContinuousMap.ext
      rintro ⟨_,x,rfl⟩
      apply Subtype.ext
      change F (bottom f x) = bottom g (h ((bottomHomeo f).symm (bottomHomeo f x)))
      rw [Homeomorph.symm_apply_apply,fb]
    rw [hd]
    exact weakOf D

private lemma cylinderConnected [PathConnectedSpace U] [PathConnectedSpace V]
    (f : C(X,Y)) (g : C(U,V)) (x : X) (y : U) (n : ℕ)
    (hc : relativeConnected n (Set.range (bottom f)))
    (F : C(MappingCylinder.Space f,MappingCylinder.Space g))
    (s : Set.MapsTo F (Set.range (bottom f)) (Set.range (bottom g)))
    (hf : F (bottom f x) = bottom g y) (hw : HPi.Spec.weakEquivalence F)
    (hr : HPi.Spec.weakEquivalence (HRelWeak.Spec.restriction F s)) :
    relativeConnected n (Set.range (bottom g)) := by
  let := pathOf (retractEquivalence g)
  let := (bottomHomeo g).pathConnectedSpace
  refine ⟨fun z => ⟨KernelGeneratorsSpec.base g y,PathConnectedSpace.joined _ _⟩,?_⟩
  intro j hj a
  let := hc.2 j hj (KernelGeneratorsSpec.base f x)
  let := (HRelWeak.comparison F s hw hr (KernelGeneratorsSpec.base f x)
    (KernelGeneratorsSpec.base g y) hf j).surjective.subsingleton
  exact (C1_3.changePoint (n := j) (PathConnectedSpace.somePath a
    (KernelGeneratorsSpec.base g y))).injective.subsingleton

private lemma simpleBottom [PathConnectedSpace U] (g : C(U,V)) (y : U) (b : V)
    (hg : Function.Bijective (inducedAt g y))
    [SimplyConnectedSpace (DeckSpec.Space (retract g) b)]
    (hp : P202Specs.Topology.Covering (projMap (retract g) b)) :
    SimplyConnectedSpace ((projMap (retract g) b) ⁻¹' Set.range (bottom g) :
      Set (DeckSpec.Space (retract g) b)) := by
  let := (bottomHomeo g).pathConnectedSpace
  let i : C(Set.range (bottom g),MappingCylinder.Space g) := ⟨Subtype.val,continuous_subtype_val⟩
  have hb : Function.Bijective (inducedAt (bottom g) y) := by
    apply ((loops _ (weakOf (retractEquivalence g)) (bottom g y)).of_comp_iff'
      (inducedAt (bottom g) y)).mp
    change Function.Bijective ((inducedAt (retract g) (bottom g y)).comp (inducedAt (bottom g) y))
    rw [← piComp]
    exact hg
  have hi : Function.Bijective (inducedAt i (KernelGeneratorsSpec.base g y)) := by
    let e := (bottomHomeo g).toHomotopyEquiv
    apply ((loops _ (weakOf e) y).of_comp_iff (inducedAt i (e y))).mp
    change Function.Bijective ((inducedAt i (e y)).comp (inducedAt e.toFun y))
    rw [← piComp]
    exact hb
  exact (Covering.restriction _ hp _ (KernelGeneratorsSpec.base g y) hi).2

open P202Specs.Topology.SubgroupCover P202.Topology.SubgroupCoverConstruction

/-- Lift the square swept out by a loop under a free homotopy.
The two vertical sides differ by prepending the original loop. -/
private theorem trackLift [CWStructure V] [ConnectedSpace V]
    (f g : C(X,V)) (H : f.Homotopy g) (x : X) :
    ∃ z : HCover.Spec.Total (f x), endpoint ⊥ z = g x ∧
      ∀ a : Path x x, ∃ γ : Path z (HCover.Spec.prepend (inducedAt f x (loopClass a)) z),
        ∀ t, endpoint ⊥ (γ t) = g (a t) := by
  obtain ⟨hl,_,hs,hp⟩ := Covering.cw V
  let b := f x
  let p : HCover.Spec.Total b → V := endpoint ⊥
  have cov : IsCoveringMap p := covering_to_library (hp b).2.1.1
  let Z : C(I,HCover.Spec.Total b) :=
    ⟨prefixClasses ⊥ (H.evalAt x),prefixClasses_continuous ⊥ hs _⟩
  have hz (s) : p (Z s) = H (s,x) := rfl
  refine ⟨Z 1,(hz 1).trans (H.apply_one _),fun a => ?_⟩
  let l := a.map f.continuous
  let d := inducedAt f x (loopClass a)
  let c : C(I,HCover.Spec.Total b) := ⟨prefixClasses ⊥ l,prefixClasses_continuous ⊥ hs _⟩
  let F : C(I × I,V) := ⟨fun w => H (w.1,a w.2),
    H.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))⟩
  have h0 (t) : F (0,t) = p (c t) := H.apply_zero _
  let L := cov.liftHomotopy F c h0
  have hL (s t) : p (L (s,t)) = H (s,a t) := congrFun (cov.liftHomotopy_lifts F c h0) (s,t)
  have zero : (fun s => L (s,0)) = Z := by
    apply cov.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      Z.continuous _ 0
    · exact (cov.liftHomotopy_zero F c h0 0).trans ((prefixClasses_zero ⊥ l).trans
        (prefixClasses_zero ⊥ (H.evalAt x)).symm)
    · funext s
      exact (hL s 0).trans (by rw [a.source]; exact (hz s).symm)
  have one : (fun s => L (s,1)) = fun s => HCover.Spec.prepend d (Z s) := by
    refine cov.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      ((HCover.continuous_prepend d).comp Z.continuous) ?_ 0 ?_
    · funext s
      exact (hL s 1).trans (by rw [a.target]; exact (hz s).symm)
    · refine (cov.liftHomotopy_zero F c h0 1).trans ((prefixClasses_one ⊥ l).trans ?_)
      have hd : d = loopClass l := inducedFormula X V x b (⟨f,rfl⟩ : PointedMap X V x b) a
      have hZ : Z 0 = SubgroupCover.basepoint (⊥ : Subgroup (Pi1 V b)) :=
        prefixClasses_zero ⊥ (H.evalAt x)
      rw [hZ,hd]
      change mkClass ⊥ (.mk l) = HCover.Spec.prepend (loopClass l)
        (mkClass ⊥ (Path.Homotopic.Quotient.refl b))
      rw [HCover.prependClass,Path.Homotopic.Quotient.trans_refl]
      rfl
  exact ⟨⟨⟨fun t => L (1,t),L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    congrFun zero 1,congrFun one 1⟩,fun t => (hL 1 t).trans (H.apply_one _)⟩

private theorem inducedProduct {B : Set Y} (F : C(X,Y)) (s : Set.MapsTo F A B)
    {x : A} {y : B} (he : F x = y.val) {n : ℕ}
    [L : Group (relativePi (n+1) A x)] [M : Group (relativePi (n+1) B y)]
    (hL : laws L) (hM : laws M) (a b : relativePi (n+1) A x) :
    induced (n+1) F s he (a*b) = induced (n+1) F s he a * induced (n+1) F s he b := by
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  let push (c : relativeCube (n+1) A x) : relativeCube (n+1) B y :=
    ⟨F.comp c.val,admissible_comp F s he c.property⟩
  obtain ⟨c,hc,h⟩ := hL 0 a b
  obtain ⟨d,hd,k⟩ := hM 0 (push a) (push b)
  have eq : push c = d := by
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨z,t⟩
    change F (c.val (z,t)) = _
    rw [hc,hd]
    split <;> rfl
  change induced (n+1) F s he (cls a * cls b) = cls (push a) * cls (push b)
  rw [← h,← k,← eq]
  rfl

/-- Assemble the equivariant singular comparison and the lifted Hurewicz map.
This formulation allows a cellular preimage given by equality of carriers. -/
private theorem identify [CompactlyGeneratedSpace E] [PathConnectedSpace E]
    (hp : IsCoveringMap p) [SimplyConnectedSpace (p ⁻¹' A : Set E)]
    (x : (p ⁻¹' A : Set E)) (n : ℕ) (hc : relativeConnected (n+1) A)
    (K : Chains G) (B : Set E) (hB : B = p ⁻¹' A)
    (D : G → C(E,E)) (hd : ∀ g z, p (D g z) = p z) (hs : ∀ g, Set.MapsTo (D g) B B)
    (cmp : ∃ t : homology K (n+1) ≃+ (R (n+2)).obj (boundaryPair E B),
      ∀ g : G, ∀ z, t (MonoidAlgebra.single g (1 : ℤ) • z) =
        (R (n+2)).map (show boundaryPair E B ⟶ boundaryPair E B from
          ⟨TopCat.ofHom (D g), hs g⟩) (t z)) :
    (∀ i : ℕ, i < n+2 → Subsingleton ((R i).obj (boundaryPair E B))) ∧
    ∃ (e : relativePi (n+1) A (imagePoint p x) ≃ homology K (n+1))
      (L : Group (relativePi (n+1) A (imagePoint p x))), letI := L
      laws L ∧ (∀ a b, e (a*b) = e a + e b) ∧
      ∀ (g : G) (γ : Path x.val (D g x.val))
        (a b : relativeCube (n+1) A (imagePoint p x)) (H : a.val.Homotopy b.val),
        (∀ t z, z ∈ J (n+1) → H (t,z) = p (γ t)) →
        (∀ t z, z ∈ J (n+1) ∪ T (n+1) → H (t,z) ∈ A) →
        e (cls a) = MonoidAlgebra.single g (1 : ℤ) • e (cls b) := by
  subst B
  obtain ⟨v,h,L,hl,ha,hm⟩ := liftedHurewicz hp x n hc
  obtain ⟨t,ht⟩ := cmp
  refine ⟨v,h.trans t.symm.toEquiv,L,hl,fun a b => ?_,?_⟩
  · exact (congrArg t.symm (ha a b)).trans (map_add t.symm _ _)
  · intro g γ a b H hJ hT
    apply t.injective
    change t (t.symm (h (cls a))) = t (_ • t.symm (h (cls b)))
    rw [ht,t.apply_symm_apply,t.apply_symm_apply]
    exact hm (D g) (hd g) (hs g) γ a b H hJ hT

set_option maxHeartbeats 5200000 in
private theorem modelResult [CWStructure U] [CWStructure V] [PathConnectedSpace U]
    [ConnectedSpace V] [Finite (Σ n, Cell U n)] [Finite (Σ n, Cell V n)]
    (g : C(U,V)) (hg : IsCellular g) (h : C(X,U)) (k : C(X,V))
    (H : k.Homotopy (g.comp h)) (x : X) (n : ℕ)
    (hi : Function.Bijective (inducedAt g (h x)))
    (hc : relativeConnected (n+1) (Set.range (bottom g))) :
    ∃ (C D K : Chains (Pi1 V (k x))) (a : SimpleMaps.Map C D), lifted g (k x) a ∧
      Nonempty (KernelSpec.Fiber a K) ∧
      (∀ i : ℤ, i < (n : ℤ)+1 → Subsingleton (homology K i)) ∧
      Module.Finite ℤ[Pi1 V (k x)] (homology K (n+1)) ∧
      ∃ (e : relativePi (n+1) _ (KernelGeneratorsSpec.base g (h x)) ≃ homology K (n+1))
        (L : Group (relativePi (n+1) _ (KernelGeneratorsSpec.base g (h x)))), letI := L
        laws L ∧ (∀ a b, e (a*b) = e a + e b) ∧
        ∀ (a : Path x x) (u v : relativeCube (n+1) _ (KernelGeneratorsSpec.base g (h x))),
          along (a.map h.continuous) u v →
          e (cls u) = MonoidAlgebra.single (inducedAt k x (loopClass a)) (1 : ℤ) • e (cls v) := by
  let := Cells.cwStructure g hg
  let b := k x
  let p := projMap (retract g) b
  let A := Set.range (bottom g)
  obtain ⟨C,D,K,a,hl,hf,ω,s,cw,Q,⟨m⟩⟩ := cylinderRows g hg b
  let := C1_6.cwGenerated (DeckSpec.Space (retract g) b)
  have canon := (Covering.cw V).2.2.2 b
  let : SimplyConnectedSpace (HCover.Spec.Total b) := canon.1
  obtain ⟨hp,F,hF⟩ := Covering.transport (retractEquivalence g) _ canon.2.1.1
  let : SimplyConnectedSpace (DeckSpec.Space (retract g) b) := F.simplyConnectedSpace
  let : SimplyConnectedSpace (p ⁻¹' A : Set _) := simpleBottom g (h x) b hi hp
  obtain ⟨z,hz,hz'⟩ := trackLift k (g.comp h) H x
  let w : (p ⁻¹' A : Set _) := ⟨⟨(bottom g (h x),z),hz.symm⟩,Set.mem_range_self _⟩
  have hB : Q.B.carrier = p ⁻¹' A := by
    rw [Q.carrier,bottomSubcomplex_carrier]
    rfl
  let act := fun r => (Q.action.act r).map
  have proj (r) (v) : p (act r v) = p v := by
    unfold act
    rw [Q.acts]
    rfl
  obtain ⟨van,e,L,l,add,moveEq⟩ := identify (p := p) (A := A)
    (covering_to_library hp) w n hc K Q.B.carrier hB act proj Q.action.stable
    (rowComparison m (n+1) (n+2) (by omega))
  obtain ⟨lower,fin⟩ := rowVanishing m n van
  refine ⟨C,D,K,a,hl,hf,lower,fin,e,L,l,add,?_⟩
  rintro a u v ⟨M,hM⟩
  obtain ⟨γ,hγ⟩ := hz' a
  let r := inducedAt k x (loopClass a)
  let δ : Path w.val (act r w.val) :=
    { toFun := fun t => ⟨(bottom g (h (a t)),γ t),(hγ t).symm⟩
      continuous_toFun := (((bottom g).continuous.comp
        (h.continuous.comp a.continuous)).prodMk γ.continuous).subtype_mk _
      source' := by
        apply Subtype.ext
        exact Prod.ext (congrArg (fun y => bottom g (h y)) a.source) γ.source
      target' := by
        unfold act
        rw [Q.acts]
        apply Subtype.ext
        exact Prod.ext (congrArg (fun y => bottom g (h y)) a.target) γ.target }
  refine moveEq r δ u v M (fun t => (hM t).1) ?_
  rintro t q (hj|ht)
  · rw [(hM t).1 q hj]
    exact Set.mem_range_self _
  · exact (hM t).2 q ht

end

open private loops from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
set_option maxHeartbeats 4000000 in
theorem generators : KernelGeneratorsSpec.generators.{u} := by
  intro X Y _ _ _ _ f x n hX hY hf hc
  obtain ⟨U,tU,cU,fu,⟨h⟩⟩ := hX
  obtain ⟨V,tV,cV,fv,⟨k⟩⟩ := hY
  let := connOf h
  let := connOf k
  let := (Covering.cw U).2.1
  let := (Covering.cw V).2.1
  let j := k.toFun.comp f
  have hon : IsCellularOn (j.comp h.invFun) (emptySubcomplex U) := by
    intro i v hv
    simpa using hv.1
  obtain ⟨g,hg,⟨M⟩⟩ := cellularApproximation (emptySubcomplex U) _ hon
  have hom : j.Homotopic (g.comp h.toFun) :=
    (ContinuousMap.Homotopic.comp (.refl j) h.left_inv.symm).trans
      (ContinuousMap.Homotopic.comp ⟨M.toHomotopy⟩ (.refl h.toFun))
  obtain ⟨H⟩ := hom
  have hk : Function.Bijective (inducedAt k.toFun (f x)) := loops _ (weakOf k) _
  have hj : Function.Bijective (inducedAt j x) := by
    unfold j
    rw [piComp]
    exact hk.comp hf
  have hi : Function.Bijective (inducedAt g (h x)) := by
    have b := piHomotopy j _ H x hj
    rw [piComp] at b
    exact ((loops _ (weakOf h) x).of_comp_iff (inducedAt g (h x))).mp b
  obtain ⟨F,s,fb,hw,hr⟩ := cylinderMap f g h k H
  have c := cylinderConnected f g x (h x) (n+1) hc F s (fb x) hw hr
  obtain ⟨C,D,K,a,hl,ha,hv,fin,e,L,hL,add,eq⟩ := modelResult g hg h.toFun j H x n hi c
  let y := KernelGeneratorsSpec.base f x
  let z := KernelGeneratorsSpec.base g (h x)
  let t := Equiv.ofBijective _ (HRelWeak.comparison F s hw hr y z (fb x) (n+1))
  obtain ⟨P,lP,_⟩ := C1_2.groups _ _ y n
  let := P
  let := L
  refine ⟨U,V,tU,tV,cU,cV,fu,fv,h,k,g,hg,⟨H.symm⟩,hk,C,D,K,a,hl,ha,hv,fin,
    t.trans e,P,lP,?_,?_⟩
  · intro a b
    exact (congrArg e (inducedProduct F s (x := y) (y := z) (fb x) lP hL a b)).trans
      (add (t a) (t b))
  · rintro p a b ⟨N,hN⟩
    let push (u : relativeCube (n+1) _ y) : relativeCube (n+1) _ z :=
      ⟨F.comp u.val,admissible_comp F s (fb x) u.property⟩
    have hmove : along (p.map h.continuous) (push a) (push b) := by
      refine ⟨(ContinuousMap.Homotopy.refl F).comp N,fun r => ⟨?_,?_⟩⟩
      · intro w hw
        exact (congrArg F ((hN r).1 w hw)).trans (fb _)
      · intro w hw
        exact s ((hN r).2 w hw)
    have hEq := eq p (push a) (push b) hmove
    unfold j at hEq
    rw [piComp] at hEq
    exact hEq

end IndexGeometry.TOP08.KernelGenerators
