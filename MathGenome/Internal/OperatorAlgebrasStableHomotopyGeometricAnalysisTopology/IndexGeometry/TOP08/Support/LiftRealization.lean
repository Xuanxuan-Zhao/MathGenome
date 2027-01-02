import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftRealization
noncomputable section
namespace IndexGeometry.TOP08.SimpleMaps
open scoped MonoidAlgebra
universe u
open P202.Cellular P202.Topology P202Specs.Topology
namespace GeometryRows
open DeckSpec JointTopology.CellChains JointTopology.Homotopy
open KTheoryFoundations.EquivariantPrismChainsSpec
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {b : Z} {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{u} n} {l : Choices p b A}
    [CWStructure (DeckSpec.Space p b)]

theorem readRows_single {n k : ℕ} (idx : Fin k ≃ RelCell A n) (j : Fin k) :
    readRows (b := b) idx (Finsupp.single (idx j) 1) = Pi.single j 1 := by
  classical
  funext i
  change Finsupp.single (idx j) (1 : ℤ[Pi1 Z b]) (idx i) = _
  simp [Finsupp.single_apply,Pi.single_apply,eq_comm]

theorem diff_sq (P : Frame p b A ω l) (n) (x) : P.diff n (P.diff (n+1) x) = 0 := by
  obtain ⟨y,rfl⟩ := (P.coord (n+2)).surjective x
  rw [P.boundary_eq,P.boundary_eq]
  have hz : boundary P.B ℤ ℤ n (boundary P.B ℤ ℤ (n+1) y) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (square P.B ℤ ℤ n)) y
  rw [hz,map_zero]

private theorem emptyRows {k : ℕ} (h : k = 0) (x y : Fin k → ℤ[Pi1 Z b]) : x = y := by
  subst k
  exact Subsingleton.elim _ _

theorem enumerate [Finite (Σ n, Cell X n)] (P : Frame p b A ω l) :
    ∃ C : Chains (Pi1 Z b), Nonempty (Enumeration P C) := by
  classical
  letI ft (n : ℕ) : Fintype (RelCell A n) := by
    letI : Finite (Cell X n) := Finite.of_injective (Sigma.mk n : Cell X n → Σ m, Cell X m)
      (by intro x y h; exact eq_of_heq (Sigma.mk.inj h).2)
    exact Fintype.ofFinite _
  let r : ℤ → ℕ
    | .ofNat n => Fintype.card (RelCell A n)
    | .negSucc _ => 0
  have neg : ∀ i, i < 0 → r i = 0 := by
    rintro (n|n) hi
    · change (n : ℤ) < 0 at hi; omega
    rfl
  have hb : ∃ m h : ℤ, ∀ i, i < m ∨ h < i → r i = 0 := by
    obtain ⟨m,hm⟩ := (Set.finite_range (fun z : Σ n, Cell X n => z.1)).bddAbove
    refine ⟨0,m,?_⟩
    rintro (n|n) hi
    · change Fintype.card _ = 0
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun c => by
        have : n ≤ m := hm (Set.mem_range_self (f := fun z : Σ n, Cell X n => z.1) ⟨n,c.val⟩)
        change (n : ℤ) < 0 ∨ (m : ℤ) < (n : ℤ) at hi
        omega⟩
    · rfl
  let idx : ∀ n : ℕ, Fin (r n) ≃ RelCell A n := fun n => (Fintype.equivFin _).symm
  let e := fun n => readRows (b := b) (idx n)
  let d : ∀ i, (Fin (r (i+1)) → ℤ[Pi1 Z b]) →ₗ[ℤ[Pi1 Z b]] (Fin (r i) → ℤ[Pi1 Z b])
    | .ofNat n => (e n).toLinearMap ∘ₗ P.diff n ∘ₗ (e (n+1)).symm.toLinearMap
    | .negSucc _ => 0
  have db (n : ℕ) x : d n (e (n+1) x) = e n (P.diff n x) := by
    change e n (P.diff n ((e (n+1)).symm (e (n+1) x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have dd : ∀ i x, d i (d (i+1) x) = 0 := by
    rintro (n|n) x
    · obtain ⟨y,rfl⟩ := (e (n+2)).surjective x
      erw [db (n+1),db,diff_sq,map_zero]
    · rfl
  refine ⟨⟨r,hb,d,dd⟩,⟨⟨neg,idx,?_⟩⟩⟩
  intro n i j
  change d n (Pi.single i 1) j = _
  rw [← readRows_single (b := b) (idx (n+1)) i,db]
  rfl


variable {U V : Chains (Pi1 Z b)} {P : Frame p b A ω l}
    {q : C(Y,Z)} {B : Subcomplex Y} {k : Choices q b B}
    [CWStructure (DeckSpec.Space q b)] {R : Frame q b B ω k}

theorem enumBoundary (e : Enumeration P U) (n : ℕ) (x : Rows b A (n+1)) :
    U.d n (readRows (e.index (n+1)) x) = readRows (e.index n) (P.diff n x) := by
  have eq : U.d n = (readRows (e.index n)).toLinearMap ∘ₗ P.diff n ∘ₗ
      (readRows (e.index (n+1))).symm.toLinearMap := by
    apply (Pi.basisFun ℤ[Pi1 Z b] _).ext
    intro i
    rw [Pi.basisFun_apply]
    change _ = readRows _ (P.diff _ ((readRows _).symm _))
    have hs : (readRows (b := b) (e.index (n+1))).symm (Pi.single i 1) = Finsupp.single (e.index (n+1) i) 1 := by
      rw [← readRows_single (b := b) (e.index (n+1)) i,LinearEquiv.symm_apply_apply]
    rw [hs]
    funext j
    exact e.diff n i j
  rw [eq]
  simp

theorem enumerateMap {η : ∀ n, DiskOrientation.{u} n} {R : Frame q b B η k} (e : Enumeration P U) (d : Enumeration R V)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n)
    (hm : ∀ n x, R.diff n (m (n+1) x) = m n (P.diff n x)) :
    ∃ a : SimpleMaps.Map U V, ∀ (n : ℕ) i j, a.app n (Pi.single i 1) j =
      m n (Finsupp.single (e.index n i) 1) (d.index n j) := by
  let a : ∀ i, U.V i →ₗ[ℤ[Pi1 Z b]] V.V i
    | .ofNat n => (readRows (d.index n)).toLinearMap ∘ₗ m n ∘ₗ
        (readRows (e.index n)).symm.toLinearMap
    | .negSucc _ => 0
  have ha (n : ℕ) x : a n (readRows (e.index n) x) = readRows (d.index n) (m n x) := by
    change readRows _ (m n ((readRows _).symm (readRows _ x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have comm : ∀ i x, V.d i (a (i+1) x) = a i (U.d i x) := by
    rintro (n|n) x
    · obtain ⟨y,rfl⟩ := (readRows (b := b) (e.index (n+1))).surjective x
      erw [ha (n+1),enumBoundary d,enumBoundary e,ha,hm]
    · exact emptyRows (d.negative _ (by omega)) _ _
  refine ⟨⟨a,comm⟩,fun n i j => ?_⟩
  change a n (Pi.single i 1) j = _
  rw [← readRows_single (b := b) (e.index n) i,ha]
  rfl


theorem frameExists (p : C(X,Z)) (b : Z) (A : Subcomplex X)
    (hp : P202Specs.Topology.Covering (SubgroupCover.endpoint (⊥ : Subgroup (Pi1 Z b))))
    (ω : ∀ n, DiskOrientation.{u} n) :
    ∃ (_ : CWStructure (DeckSpec.Space p b)) (l : Choices p b A), Nonempty (Frame p b A ω l) := by
  let l : Choices p b A := fun n c => Classical.choice ((DeckChains.coordinates p b hp A n).1 c)
  obtain ⟨W,hW⟩ := DeckChains.frames p b hp
  exact ⟨W,l,hW A ω l⟩

theorem writeSingle {n m : ℕ} (idx : Fin m ≃ RelCell A n) (i : Fin m) :
    (readRows (b := b) idx).symm (Pi.single i 1) = Finsupp.single (idx i) 1 := by
  rw [← readRows_single (b := b) idx i,LinearEquiv.symm_apply_apply]

theorem enumApp {η : ∀ n, DiskOrientation.{u} n} {R : Frame q b B η k} (e : Enumeration P U) (d : Enumeration R V)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n)
    (a : SimpleMaps.Map U V)
    (ha : ∀ (n : ℕ) i j, a.app n (Pi.single i 1) j =
      m n (Finsupp.single (e.index n i) 1) (d.index n j))
    (n : ℕ) x : a.app n (readRows (e.index n) x) = readRows (d.index n) (m n x) := by
  have eq : a.app n = (readRows (d.index n)).toLinearMap ∘ₗ m n ∘ₗ
      (readRows (e.index n)).symm.toLinearMap := by
    apply (Pi.basisFun ℤ[Pi1 Z b] _).ext
    intro i
    rw [Pi.basisFun_apply]
    change _ = readRows _ (m _ ((readRows _).symm _))
    rw [writeSingle]
    funext j
    exact ha n i j
  rw [eq]
  simp

end GeometryRows
namespace Transport
variable {G : Type u} [Group G] {C D : Chains G}

lemma timesInv (x : Weight G) : unit x * unit x⁻¹ = 1 := by
  simp [unit,MonoidAlgebra.single_mul_single,← Units.val_mul,MonoidAlgebra.one_def]

lemma evalMono {n m : ℕ} (e : Fin n ≃ Fin m) (w : Fin n → Weight G)
    (F : (Fin n → ℤ[G]) →ₗ[ℤ[G]] (Fin m → ℤ[G]))
    (h : ∀ i, F (Pi.single i 1) = unit (w i) • Pi.single (e i) 1)
    (x : Fin n → ℤ[G]) (i : Fin n) : F x (e i) = x i * unit (w i) := by
  have eq : (LinearMap.proj (e i)).comp F =
      (LinearMap.proj i : (Fin n → ℤ[G]) →ₗ[ℤ[G]] ℤ[G]).smulRight (unit (w i)) := by
    apply (Pi.basisFun ℤ[G] (Fin n)).ext
    intro j
    simp [h,Pi.single_apply]
    split <;> simp_all
  exact DFunLike.congr_fun eq x

theorem monoEquiv (f : Map C D) (e : ∀ i, Fin (C.r i) ≃ Fin (D.r i))
    (w : ∀ i, Fin (C.r i) → Weight G)
    (h : ∀ i j, f.app i (Pi.single j 1) = unit (w i j) • Pi.single (e i j) 1) :
    Equivalence f := by
  let r (i) : D.V i →ₗ[ℤ[G]] C.V i :=
    LinearMap.pi fun j => (LinearMap.proj (e i j)).smulRight (unit (w i j)⁻¹)
  have l (i) x : r i (f.app i x) = x := by
    funext j
    change f.app i x (e i j) * unit (w i j)⁻¹ = _
    rw [evalMono _ _ _ (h i), mul_assoc,timesInv,mul_one]
  have t (i) y : f.app i (r i y) = y := by
    funext j
    obtain ⟨j,rfl⟩ := (e i).surjective j
    rw [evalMono _ _ _ (h i)]
    change y (e i j) * unit (w i j)⁻¹ * unit (w i j) = _
    rw [mul_assoc,show unit (w i j)⁻¹ * unit (w i j) = 1 by
      simpa only [inv_inv] using timesInv (w i j)⁻¹,mul_one]
  let g : Map D C := ⟨r,by
    intro i y
    apply Function.LeftInverse.injective (show Function.LeftInverse (r i) (f.app i) from l i)
    rw [← f.comm,t,t]⟩
  refine ⟨g,⟨fun _ => 0,?_⟩,⟨fun _ => 0,?_⟩⟩ <;>
    intros <;> simp [g,comp,identity,l,t]

end Transport
open P202.Cellular P202Specs.Topology P202.Topology
open JointTopology.Homotopy JointTopology.CellComparison JointTopology.CellChains
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open CategoryTheory DeckSpec SubgroupCover
namespace Transport
variable {X Y Z : Type u} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X,Y)} {q : C(X,Z)} {b : Y} {c : Z}
    {A : Subcomplex X} {ω η : ∀ n, DiskOrientation.{u} n}
    {l : Choices p b A} {k : Choices q c A}
variable {φ : Pi1 Y b →* Pi1 Z c}
section
variable [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q c)]
    (P : Frame p b A ω l) (Q : Frame q c A η k)
    (F : Over p q b c φ)

def Over.lift (n : ℕ) (i : RelCell A n) : Lift q c i.val :=
  ⟨F.map.comp (l n i).val,fun z => (F.base _).trans ((l n i).property z)⟩

private theorem orient {n : ℕ} (a d : DiskOrientation.{u} n) :
    ∃ s : ℤˣ, a 1 = (s : ℤ) • d 1 := by
  let e := a.trans d.symm
  have h (r : ℤ) : e r = r * e 1 := by
    simpa using e.map_smul r (1 : ℤ)
  have eu : IsUnit (e 1) := by
    obtain ⟨r,hr⟩ := e.surjective 1
    have er : r * e 1 = 1 := (h r).symm.trans hr
    exact ⟨⟨_,r,(mul_comm _ _).trans er,er⟩,rfl⟩
  obtain ⟨s,hs⟩ := eu
  refine ⟨s,?_⟩
  rw [hs,← map_zsmul d,smul_eq_mul,mul_one]
  exact (d.apply_symm_apply (a 1)).symm


theorem pushEquiv (n : ℕ) (g : Pi1 Y b) :
    leftC P.action g n ≫ push P Q F n = push P Q F n ≫ leftC Q.action (φ g) n := by
  unfold push leftC layerPush
  rw [← Functor.map_comp,← Functor.map_comp]
  congr 1
  apply PairMap.ext
  ext z
  apply Subtype.ext
  change F.map ((P.action.act g).map z.val) = (Q.action.act (φ g)).map (F.map z.val)
  rw [P.acts,Q.acts,F.equiv]

set_option backward.isDefEq.respectTransparency false in
theorem generator (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Z c))))
    (n : ℕ) (i : RelCell A n) :
    ∃ w : Weight (Pi1 Z c),
      Q.coord n (push P Q F n ((P.coord n).symm (Finsupp.single i 1))) =
        Finsupp.single i (unit w) := by
  obtain ⟨g,hg⟩ := (DeckChains.translate_bijective hp (k n i)).surjective
    (Over.lift (l := l) F n i)
  obtain ⟨s,hs⟩ := orient (ω n) (η n)
  refine ⟨(s,g),?_⟩
  let j := Q.idx n ⟨i,Over.lift (l := l) F n i⟩
  let a := P.idx n ⟨i,l n i⟩
  let d := Q.idx n ⟨i,k n i⟩
  have eq : push P Q F n (diskClass P.B n a (ω n)) = diskClass Q.B n j (ω n) := by
    apply DeckChains.push_disk
    intro z
    unfold a j
    rw [P.chart,Q.chart]
    rfl
  have eg : leftC Q.action g n (diskClass Q.B n d (η n)) = diskClass Q.B n j (η n) := by
    apply DeckChains.push_disk
    intro z
    unfold d j
    rw [Q.chart,Q.chart,Q.acts]
    exact congrArg (fun t : Lift q c i.val => t.val z) hg
  have sign : diskClass Q.B n j (ω n) = (s : ℤ) • diskClass Q.B n j (η n) := by
    unfold diskClass
    rw [hs]
    exact map_zsmul _ _ _
  have ga : P.coord n (diskClass P.B n a (ω n)) = Finsupp.single i 1 := P.gen n i
  have gd : Q.coord n (diskClass Q.B n d (η n)) = Finsupp.single i 1 := Q.gen n i
  rw [← ga,AddEquiv.symm_apply_apply,eq,sign,← eg,map_zsmul,Q.equivariant,gd,
      Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.smul_single]
  simp [unit]

end
open GeometryRows
set_option backward.isDefEq.respectTransparency false
section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {q : C(Y,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y}
    {l : Choices p b A} {k : Choices q b B}
    {ω η : ∀ n, DiskOrientation.{u} n}
    {P : Frame p b A ω l} {Q : Frame q b B η k}
    {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)

theorem coordBoundary (n : ℕ) x :
    U.d n (coord e (n+1) x) = coord e n (boundary P.B ℤ ℤ n x) := by
  change U.d n (readRows _ (P.coord _ x)) = readRows _ _
  erw [enumBoundary e n,P.boundary_eq]
  rfl

theorem coordLinear (n m : ℕ) (F : group P.B ℤ ℤ n ⟶ group Q.B ℤ ℤ m)
    (h : ∀ g, leftC P.action g n ≫ F = F ≫ leftC Q.action g m) :
    ∃ a : U.V n →ₗ[ℤ[Pi1 Z b]] V.V m, ∀ x, a (coord e n x) = coord d m (F x) := by
  let T : Rows b A n →+ Rows b B m := (Q.coord m).toAddMonoidHom.comp
    (F.hom.toAddMonoidHom.comp (P.coord n).symm.toAddMonoidHom)
  have ht x : T (P.coord n x) = Q.coord m (F x) := by
    change Q.coord m (F ((P.coord n).symm (P.coord n x))) = _
    rw [AddEquiv.symm_apply_apply]
  obtain ⟨a,ha⟩ := DeckSum.linearize T (by
    intro g x
    obtain ⟨z,rfl⟩ := (P.coord n).surjective x
    rw [← P.equivariant,ht,ht,← Q.equivariant]
    exact congrArg (Q.coord m) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h g)) z))
  refine ⟨(readRows (d.index m)).toLinearMap ∘ₗ a ∘ₗ (readRows (e.index n)).symm.toLinearMap,?_⟩
  intro x
  change readRows _ (a ((readRows _).symm (readRows _ (P.coord n x)))) = readRows _ _
  rw [LinearEquiv.symm_apply_apply,ha,ht]
  rfl

theorem realize (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : Set.MapsTo F.map P.B.carrier Q.B.carrier)
    (hf : ∀ g x, F.map (move g x) = move g (F.map x)) :
    ∃ a, Realizes e d a F h := by
  have he (n : ℕ) (g : Pi1 Z b) :
      leftC P.action g n ≫ layerPush P.B Q.B F h n =
        layerPush P.B Q.B F h n ≫ leftC Q.action g n := by
    unfold leftC layerPush
    rw [← Functor.map_comp,← Functor.map_comp]
    congr 1
    apply PairMap.ext
    ext z
    apply Subtype.ext
    change F.map ((P.action.act g).map z.val) = (Q.action.act g).map (F.map z.val)
    rw [P.acts,Q.acts,hf]
  choose a ha using fun n => coordLinear e d n n _ (he n)
  let t : ∀ i, U.V i →ₗ[ℤ[Pi1 Z b]] V.V i
    | .ofNat n => a n
    | .negSucc _ => 0
  refine ⟨⟨t,?_⟩,ha⟩
  rintro (n|n) x
  · obtain ⟨z,rfl⟩ := (coord e (n+1)).surjective x
    change V.d n (a (n+1) _) = a n (U.d n _)
    rw [ha,coordBoundary,coordBoundary,ha]
    exact congrArg (coord d n) (DeckChains.Sweep.top_boundary (chainMapOf P.B Q.B ℤ ℤ F h) n z)
  · funext i
    have he := d.negative (Int.negSucc n) (by omega)
    have := i.isLt
    omega

theorem realizeEntries (a : SimpleMaps.Map U V)
    (m : ∀ n, Rows b A n →ₗ[ℤ[Pi1 Z b]] Rows b B n)
    (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : Set.MapsTo F.map P.B.carrier Q.B.carrier)
    (hm : ∀ n x, m n (P.coord n x) = Q.coord n (layerPush P.B Q.B F h n x))
    (ha : ∀ (n : ℕ) i j, a.app n (Pi.single i 1) j =
      m n (Finsupp.single (e.index n i) 1) (d.index n j)) : Realizes e d a F h := by
  intro n x
  change a.app n (readRows _ (P.coord n x)) = readRows _ (Q.coord n _)
  rw [enumApp e d m a ha,hm]

theorem realizeComp {W : Type u} [TopologicalSpace W] [CWStructure W] {r : C(W,Z)}
    [CWStructure (DeckSpec.Space r b)] {J : Subcomplex W} {s : Choices r b J}
    {δ : ∀ n, DiskOrientation.{u} n} {T : Frame r b J δ s} {L : Chains (Pi1 Z b)}
    (j : Enumeration T L) {a : SimpleMaps.Map U V} {c : SimpleMaps.Map V L}
    {F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b)}
    {H : CellularMap (DeckSpec.Space q b) (DeckSpec.Space r b)}
    {h : Set.MapsTo F.map P.B.carrier Q.B.carrier}
    {k' : Set.MapsTo H.map Q.B.carrier T.B.carrier}
    (ha : Realizes e d a F h) (hc : Realizes d j c H k') :
    Realizes e j (SimpleMaps.comp c a) (H.comp F) (k'.comp h) := by
  intro n x
  have eq : layerPush P.B T.B (H.comp F) (k'.comp h) n =
      layerPush P.B Q.B F h n ≫ layerPush Q.B T.B H k' n := by
    unfold layerPush
    rw [← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext; rfl))
  change c.app n (a.app n _) = _
  rw [ha,hc,eq]
  rfl
end


section
variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    [CWStructure X] {p q : C(X,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {l : Choices p b A} {k : Choices q b A}
    {ω η : ∀ n, DiskOrientation.{u} n}
    {P : Frame p b A ω l} {Q : Frame q b A η k}
    {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)

theorem overMonomial (F : Over p q b b (MonoidHom.id _))
    (hp : P202Specs.Topology.Covering (endpoint (⊥ : Subgroup (Pi1 Z b)))) :
    ∃ a, Realizes e d a (Over.cell P Q F) (Over.stable P Q F) ∧ Monomial a := by
  obtain ⟨a,ha⟩ := realize e d (Over.cell P Q F) (Over.stable P Q F) F.equiv
  choose w hw using generator P Q F hp
  let idx : ∀ i, Fin (U.r i) ≃ Fin (V.r i)
    | .ofNat n => (e.index n).trans (d.index n).symm
    | .negSucc _ => finCongr ((e.negative _ (by omega)).trans (d.negative _ (by omega)).symm)
  let t : ∀ i, Fin (U.r i) → Weight (Pi1 Z b)
    | .ofNat n => fun j => w n (e.index n j)
    | .negSucc _ => fun _ => (1,1)
  refine ⟨a,ha,idx,t,?_⟩
  rintro (n|n) j
  · let x := (P.coord n).symm (Finsupp.single (e.index n j) 1)
    have hx : coord e n x = Pi.single j 1 := by
      change readRows _ (P.coord n ((P.coord n).symm _)) = _
      rw [AddEquiv.apply_symm_apply,readRows_single]
    erw [← hx,ha n x]
    change readRows (d.index n) (Q.coord n (push P Q F n x)) =
      unit (w n (e.index n j)) • Pi.single (idx n j) 1
    unfold x
    rw [hw,← readRows_single (b := b) (d.index n) (idx n j),← map_smul,
      Finsupp.smul_single,smul_eq_mul,mul_one,show d.index n (idx n j) = e.index n j from
        (d.index n).apply_symm_apply _]
  · have he := e.negative (Int.negSucc n) (by omega)
    have := j.isLt
    omega
end

section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {q : C(Y,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y}
    {l : Choices p b A} {k : Choices q b B}
    {ω η : ∀ n, DiskOrientation.{u} n}
    {P : Frame p b A ω l} {Q : Frame q b B η k}
    {U V : Chains (Pi1 Z b)} (e : Enumeration P U) (d : Enumeration Q V)

open KTheoryFoundations.EquivariantPrismChainsSpec
set_option maxHeartbeats 1500000 in
theorem realizeHomotopy {a c : SimpleMaps.Map U V}
    {F H : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b)}
    {h : Set.MapsTo F.map P.B.carrier Q.B.carrier} {j : Set.MapsTo H.map P.B.carrier Q.B.carrier}
    (ha : Realizes e d a F h) (hc : Realizes e d c H j)
    (K : P202Specs.PrismHomotopy.PairHomotopy (onTotal P.B Q.B F h) (onTotal P.B Q.B H j))
    (he : ∀ g t x, K.homotopy (t,(P.action.act g).map x) =
      (Q.action.act g).map (K.homotopy (t,x))) : Homotopic a c := by
  obtain ⟨M,N,s,hm,hn,hs⟩ :=
    DeckChains.cellularHomotopy P.action Q.action (MonoidHom.id _) F H h j K he
  choose r hr using fun n => coordLinear e d n (n+1) (s.hom n (n+1)) (fun g => hs g _ _)
  let t : ∀ i, U.V i →ₗ[ℤ[Pi1 Z b]] V.V (i+1)
    | .ofNat n => r n
    | .negSucc _ => 0
  refine ⟨t,?_⟩
  have rel (n : ℕ) : (ComplexShape.down ℕ).Rel (n+1) n := rfl
  rintro (n|n) x
  · obtain ⟨z,rfl⟩ := (coord e (n+1)).surjective x
    have eq := s.comm (n+1)
    rw [dNext_eq _ (rel n),prevD_eq _ (rel (n+1)),hm,hn] at eq
    simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d] at eq
    have aux := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) z
    change c.app (↑(n+1 : ℕ)) _ = a.app (↑(n+1 : ℕ)) _ +
      V.d (↑(n+1 : ℕ)) (r (n+1) _) + r n (U.d n _)
    erw [hc (n+1),ha (n+1),hr (n+1),coordBoundary d (n+1),coordBoundary e n,hr n]
    rw [add_comm (_ + _) (coord d _ _), add_comm (coord d _ _) (coord d _ _),← add_assoc,← map_add,← map_add]
    exact congrArg (coord d (n+1)) aux
  · cases n with
    | zero =>
      obtain ⟨z,rfl⟩ := (coord e 0).surjective x
      have eq := s.comm 0
      rw [dNext_eq_zero _ _ (by simp),zero_add,prevD_eq _ (rel 0),hm,hn] at eq
      simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d] at eq
      have aux := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) z
      change c.app (↑(0 : ℕ)) _ = a.app (↑(0 : ℕ)) _ + V.d (↑(0 : ℕ)) (r 0 _) + 0
      erw [add_zero,hc 0,ha 0,hr 0,coordBoundary d 0]
      rw [add_comm,← map_add]
      exact congrArg (coord d 0) aux
    | succ n =>
      funext i
      have hn := d.negative (Int.negSucc (n+1)+1) (by omega)
      have := i.isLt
      omega
end


end Transport
end IndexGeometry.TOP08.SimpleMaps
