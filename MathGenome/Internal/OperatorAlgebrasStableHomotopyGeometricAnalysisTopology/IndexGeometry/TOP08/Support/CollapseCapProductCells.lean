import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeHomologyKunneth
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseCapProductCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseLayer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseCapDiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreCellularPages
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open CategoryTheory HomologicalComplex P202.Cellular CellPages JointTopology.CellComparison
open P202Specs.SingularChains P202Specs.AlexanderWhitney P202Specs.RelativeSingularChains
open P202Specs.CellularChains KTheoryFoundations.EquivariantPrismChainsSpec CollapseComparison
open scoped TensorProduct Classical
open ProductSpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {X : TopCat.{u}} [CWStructure X] {j d n : ℕ}

lemma chart_unique (a : Rect X n) {f g : referenceDiskPair.{u} n ⟶ ProductSpec.layer X n}
    (hf : Chart a f) (hg : Chart a g) : f = g := by
  have he : f.map = g.map := by
    ext t
    exact Subtype.ext ((hf t).trans (hg t).symm)
  exact PairMap.ext f g he

theorem productDiskCoordinates : diskType.{u} := by
  intro X _ _ n ω
  let := Product.structureOnProduct X
  have h : ∃ B : Rel X n ≃ₗ[ℤ] (Rect X n →₀ ℤ), Reads ω B := by
    obtain ⟨B,hB⟩ := P202.Homology.cellularOrientedCoordinates (X × X) ℤ ℤ n (ω n)
    exact ⟨B, fun a => ⟨characteristicPairMap n (X := X × X) a, fun _ => rfl, hB a⟩⟩
  have eq : coords ω = h.choose.toLinearMap := dite_eq_left h
  refine ⟨⟨_,h.choose_spec,eq⟩,?_⟩
  intro a f hf m
  obtain ⟨g,hg,he⟩ := h.choose_spec a
  rw [eq,chart_unique a hf hg]
  exact he m

lemma lift_exists (d₁ d₂ : C(sk X n,X)) (h : productSkeleton d₁ d₂ n) :
    ∃ f, Lifted d₁ d₂ f := by
  have hm (x : sk X n) : (d₂ x,d₁ x) ∈ @skeletonLT (X × X) _ (rectangles X) (n+1) := by
    obtain ⟨i,j,hij,h₁,h₂⟩ := h x
    obtain ⟨p,hp,u⟩ := Set.mem_iUnion₂.mp h₁
    obtain ⟨q,hq,v⟩ := Set.mem_iUnion₂.mp h₂
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp u
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp v
    let c : Rect X (q+p) := ⟨(⟨q,b⟩,⟨p,a⟩),rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨q+p,by omega,Set.mem_iUnion.mpr ⟨c,
      (Product.open_eq c).symm ▸ (show (d₂ x,d₁ x) ∈ openCell X q b ×ˢ openCell X p a from ⟨hb,ha⟩)⟩⟩
  exact ⟨⟨fun x => ⟨_,hm x⟩,(d₂.prodMk d₁).continuous.subtype_mk _⟩,fun _ => rfl⟩

theorem productImage : imageType.{u} := by
  intro X _ _ n d₁ d₂ h c
  have hf := lift_exists d₁ d₂ h
  have hz : ∃ z, Represents c z :=
    ((CollapseOrientation.integral (sk X n) n).chain c).imp fun _ hz => hz.1
  exact ⟨_,_,hf.choose_spec,hz.choose_spec,by rw [imageClass,dite_eq_left hf,dite_eq_left hz]⟩

lemma comparison_filtered (A : Subcomplex X) : Filtered (CellPages.comparison A).hom := by
  let act : Action Unit A :=
    { act := fun _ => CellularMap.id X
      one := fun _ => rfl
      mul := fun _ _ _ => rfl
      stable := fun _ _ h => h
      perm := fun _ _ => Equiv.refl _
      transport := fun _ _ _ _ => rfl
      free := fun _ _ _ _ => Subsingleton.elim _ _ }
  exact (existsComparison act).1.some.filtered

open private contractCap left_zero right_diff from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseCapDiagonal

variable {G : Ab.{u}}

lemma productCap_cycle (e : j+d=n) (v : (Sing (emptyPair X)).X j →+ G)
    (hv : coD (Sing (emptyPair X)) G j (j+1) v = 0)
    (c : PDSpec.cycles (X := productSpace X X) ∅ n) :
    chD (Sing (emptyPair X)) G d (d-1) (productCap e v c.val) = 0 := by
  cases d with
  | zero =>
    change tens G ((Sing (emptyPair X)).d 0 (0-1)) _ = 0
    rw [(Sing (emptyPair X)).shape _ _ (by simp)]
    simp [tens]
  | succ d =>
    subst n
    have h := LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity ℤ X X (j+d)) c.val
    have hc : boundary ℤ ℤ (productSpace X X) (j+d) c.val = 0 :=
      (CollapseOrientation.memCycle c.val).mp c.property (j+d)
    erw [LinearMap.comp_apply,LinearMap.comp_apply,hc,map_zero] at h
    let z := aw ℤ X X (j+d+1) c.val
    have he := congrArg (contractCap v d) (congrFun h ⟨(j,d),rfl⟩)
    change contractCap v d (leftBoundary ℤ X X j d (z ⟨(j+1,d),by dsimp; omega⟩) +
      (-1 : ℤ)^j • rightBoundary ℤ X X j d (z ⟨(j,d+1),rfl⟩)) = contractCap v d 0 at he
    rw [map_zero,map_add,left_zero v hv,zero_add,map_zsmul,right_diff] at he
    rcases neg_one_pow_eq_or ℤ j with hsign | hsign <;>
      rw [hsign] at he
    · rw [one_zsmul] at he; exact he
    · rw [neg_one_zsmul,neg_eq_zero] at he; exact he

abbrev cellRead (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X))) (j : ℕ) :=
  (E.inv.f j).hom.comp (capProjection X j)

def awCells (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (e : j+d=n) (z : Chains ℤ (productSpace X X) n) :=
  TensorProduct.map (cellRead E j) (cellRead E d) (aw ℤ X X n z ⟨(j,d),e⟩)

abbrev contractCells (v : (CCell (emptyPair X)).X j →+ G) (d : ℕ) :=
  TensorProduct.map (show (CCell (emptyPair X)).X j →ₗ[ℤ] G from
    { toFun := v, map_add' := map_add v, map_smul' := fun r x => by
        exact (congrArg v (int_smul_eq_zsmul (inferInstanceAs (Module ℤ ((CCell (emptyPair X)).X j))) r x)).trans (map_zsmul v r x) }) (LinearMap.id (R := ℤ) (M := (CCell (emptyPair X)).X d))

lemma contract_awCells (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (e : j+d=n) (z : Chains ℤ (productSpace X X) n)
    (v : (CCell (emptyPair X)).X j →+ G) :
    contractCells v d (awCells E e z) = tens G (E.inv.f d)
      (productCap e (v.comp (E.inv.f j).hom.toAddMonoidHom) z) := by
  change contractCells v d (TensorProduct.map (cellRead E j) (cellRead E d)
    (aw ℤ X X n z ⟨(j,d),e⟩)) = tens G (E.inv.f d)
      (contractCap (v.comp (E.inv.f j).hom.toAddMonoidHom) d (aw ℤ X X n z ⟨(j,d),e⟩))
  generalize aw ℤ X X n z ⟨(j,d),e⟩ = t
  induction t using TensorProduct.inductionOn with
  | tmul => rfl
  | add a b ha hb => simp only [map_add,ha,hb]

lemma returnCap (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (e : j+d=n) (c : PDSpec.cycles (X := productSpace X X) ∅ n)
    (v : (CCell (emptyPair X)).X j →+ G)
    (hv : coD (CCell (emptyPair X)) G j (j+1) v = 0) :
    tens G (E.hom.f d) (contractCells v d (awCells E e c.val)) -
      productCap e (v.comp (E.inv.f j).hom.toAddMonoidHom) c.val ∈
        (chD (Sing (emptyPair X)) G (d+1) d).range := by
  let J := Sing (emptyPair X)
  let w := v.comp (E.inv.f j).hom.toAddMonoidHom
  let t := productCap e w c.val
  have ht : tens G (J.d d (d-1)) t = 0 :=
    productCap_cycle e w ((pullComplex G j E.inv).cycles v hv) c
  let H := E.homotopyInvHomId
  rw [contract_awCells]
  refine ⟨tens G (H.hom d (d+1)) t,?_⟩
  change tens G (J.d (d+1) d) (tens G (H.hom d (d+1)) t) =
    tens G (E.hom.f d) (tens G (E.inv.f d) t) - t
  rw [tens_comp,tens_comp,homotopyAt d E.inv E.hom H,tens_sum,tens_sum,
    ← tens_comp G (J.d d (d-1)),ht,map_zero,zero_add,tens_id,add_sub_cancel_right]

abbrev cellTensor (X : TopCat.{u}) [CWStructure X] (j d : ℕ) :=
  (CCell (emptyPair X)).X j ⊗[ℤ] (CCell (emptyPair X)).X d

def componentBoundary (x : cellTensor X j d) : Prop :=
  let C := CCell (emptyPair X)
  ∃ (a : cellTensor X (j+1) d) (b : cellTensor X j (d+1)),
    x = ((C.d (j+1) j).hom.rTensor (C.X d)) a + ((C.d (d+1) d).hom.lTensor (C.X j)) b

lemma contract_boundary (v : (CCell (emptyPair X)).X j →+ G)
    (hv : coD (CCell (emptyPair X)) G j (j+1) v = 0)
    {x : cellTensor X j d} (hx : componentBoundary x) :
    contractCells v d x ∈ (chD (CCell (emptyPair X)) G (d+1) d).range := by
  let C := CCell (emptyPair X)
  obtain ⟨a,b,rfl⟩ := hx
  have h : contractCells v d (((C.d (j+1) j).hom.rTensor (C.X d)) a) = 0 := by
    induction a using TensorProduct.inductionOn with
    | tmul u w =>
      change v ((C.d (j+1) j) u) ⊗ₜ[ℤ] w = 0
      rw [show v ((C.d (j+1) j) u) = 0 from DFunLike.congr_fun hv u,TensorProduct.zero_tmul]
    | add a b ha hb => simp only [map_add,ha,hb,zero_add]
  rw [map_add,h,zero_add]
  refine ⟨contractCells v (d+1) b,?_⟩
  clear h
  induction b using TensorProduct.inductionOn with
  | tmul => rfl
  | add a b ha hb => simp only [map_add,ha,hb]

variable [Finite (Σ k, Cell X k)]
def matrixTensor (ω : ∀ k, DiskOrientation.{u} k) (e : j+d=n)
    (d₁ d₂ : C(sk X n,X)) (c : PDSpec.cycles (X := sk X n) ∅ n) : cellTensor X j d :=
  letI := cellList X j
  letI := cellList X d
  ∑ a : CellAt X j, ∑ b : CellAt X d, productDegrees ω e d₁ d₂ c a b •
    (DeckSpec.diskClass (emptyPair X) j a (ω j) ⊗ₜ[ℤ]
      DeckSpec.diskClass (emptyPair X) d b (ω d))

def tensorComparison : Prop :=
  ∀ {X : TopCat.{u}} [CWStructure X] [Finite (Σ k, Cell X k)] {j d n : ℕ}
    (ω : ∀ k, DiskOrientation.{u} k) (e : j+d=n),
    ∃ ε : ℤˣ, ∀ (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X))),
    Filtered E.hom → ∀ (d₁ d₂ : C(sk X n,X)), productSkeleton d₁ d₂ n →
    ∀ (c : PDSpec.cycles (X := sk X n) ∅ n),
    componentBoundary (matrixTensor ω e d₁ d₂ c - (ε : ℤ) • awCells E e
      (((chainMap ℤ ℤ (TopCat.ofHom (d₂.prodMk d₁))).f n).hom c.val))

theorem productCells_of_tensorComparison (H : tensorComparison.{u}) : formulaType.{u} := by
  intro X _ _ j d n ω e
  obtain ⟨ε,hε⟩ := H (X := X) ω e
  refine ⟨ε,?_⟩
  intro E hE d₁ d₂ hd c G v hv
  let z : PDSpec.cycles (X := productSpace X X) ∅ n := ⟨_,capPush_cycle (d₂.prodMk d₁) c⟩
  let R := (chD (Sing (emptyPair X)) G (d+1) d).range
  have h := contract_boundary v hv (hε E hE d₁ d₂ hd c)
  have h' := (pushComplex G d E.hom).boundaries
  obtain ⟨b,hb⟩ := h
  have hm := h' b
  rw [hb] at hm
  change tens G (E.hom.f d) (contractCells v d (matrixTensor ω e d₁ d₂ c -
    (ε : ℤ) • awCells E e z.val)) ∈ R at hm
  rw [map_sub,map_zsmul,map_sub,map_zsmul] at hm
  have ht := R.zsmul_mem (returnCap E e z v hv) (ε : ℤ)
  rw [smul_sub] at ht
  have hs := R.add_mem hm ht
  rw [sub_add_sub_cancel] at hs
  unfold matrixTensor at hs
  simp only [map_sum,map_zsmul] at hs
  exact hs


open P202Specs.ShuffleModel

lemma shuffle_aw_mod (X : TopCat.{u}) (t : Total ℤ X X n)
    (ht : ((tensorComplex ℤ X X).d n (n-1)).hom t = 0)
    (z : Chains ℤ (productSpace X X) n)
    (b : Chains ℤ (productSpace X X) (n+1))
    (hb : z - shuffle ℤ X X n t = boundary ℤ ℤ (productSpace X X) n b) :
    ∃ u, aw ℤ X X n z - t = totalBoundary ℤ X X n u := by
  obtain ⟨E,he,hi⟩ := P202.EilenbergZilber.equivalence ℤ X X
  let T := tensorComplex ℤ X X
  let H := E.homotopyInvHomId
  have h : aw ℤ X X n (shuffle ℤ X X n t) =
      totalBoundary ℤ X X n ((H.hom n (n+1)).hom t) + t := by
    have p := homotopyAt n E.inv E.hom H
    rw [he,hi,show (tensorComplex ℤ X X).d (n+1) n = ModuleCat.ofHom (totalBoundary ℤ X X n) by simp only [tensorComplex,ChainComplex.of_d]] at p
    have q := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom p) t
    change aw ℤ X X n (shuffle ℤ X X n t) =
      (show Total ℤ X X n from (H.hom (n-1) n).hom ((T.d n (n-1)).hom t)) +
        totalBoundary ℤ X X n ((H.hom n (n+1)).hom t) + t at q
    erw [ht,map_zero,zero_add] at q
    exact q
  refine ⟨aw ℤ X X (n+1) b + (show Total ℤ X X (n+1) from (H.hom n (n+1)).hom t),?_⟩
  have q := LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity ℤ X X n) b
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at q
  rw [sub_eq_iff_eq_add.mp hb,map_add,h,map_add]
  erw [q]
  rw [← add_assoc,add_sub_cancel_right]
  rfl

lemma cellRead_boundary (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (i : ℕ) (x : Chains ℤ X (i+1)) :
    cellRead E i (boundary ℤ ℤ X i x) =
      ((CCell (emptyPair X)).d (i+1) i).hom (cellRead E (i+1) x) := by
  let F := projection (chainFunctor ℤ ℤ) ⟨X,(emptyPair X).carrier⟩ ≫ E.inv
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.comm (i+1) i)) x).symm

lemma read_total_boundary (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (e : j+d=n) (u : Total ℤ X X (n+1)) :
    componentBoundary (TensorProduct.map (cellRead E j) (cellRead E d)
      (totalBoundary ℤ X X n u ⟨(j,d),e⟩)) := by
  let C := CCell (emptyPair X)
  let L (p q : ℕ) := TensorProduct.map (cellRead E p) (cellRead E q)
  let a : Summand ℤ X X (j+1) d := u ⟨(j+1,d),by dsimp; omega⟩
  let b : Summand ℤ X X j (d+1) := u ⟨(j,d+1),by dsimp; omega⟩
  refine ⟨L (j+1) d a, (-1 : ℤ)^j • L j (d+1) b,?_⟩
  change L j d (leftBoundary ℤ X X j d a + (-1 : ℤ)^j • rightBoundary ℤ X X j d b) = _
  rw [map_add,map_zsmul,map_zsmul]
  congr 1
  · generalize a = x
    induction x using TensorProduct.inductionOn with
    | tmul s t =>
      change cellRead E j (boundary ℤ ℤ X j s) ⊗ₜ[ℤ] cellRead E d t =
        (C.d (j+1) j).hom (cellRead E (j+1) s) ⊗ₜ[ℤ] cellRead E d t
      rw [cellRead_boundary]
    | add x y hx hy => simp only [map_add,hx,hy]
  · apply congrArg ((-1 : ℤ)^j • ·)
    generalize b = x
    induction x using TensorProduct.inductionOn with
    | tmul s t =>
      change cellRead E j s ⊗ₜ[ℤ] cellRead E d (boundary ℤ ℤ X d t) =
        cellRead E j s ⊗ₜ[ℤ] (C.d (d+1) d).hom (cellRead E (d+1) t)
      rw [cellRead_boundary]
    | add x y hx hy => simp only [map_add,hx,hy]

section TensorHomotopy
variable {C : CellPages.Complex.{u}}
abbrev slot (C : CellPages.Complex.{u}) (j d : ℕ) := C.X j ⊗[ℤ] C.X d
abbrev Ld (C : CellPages.Complex.{u}) (j d : ℕ) (i : ℕ) :=
  (C.d j i).hom.rTensor (C.X d)
abbrev Rd (C : CellPages.Complex.{u}) (j d : ℕ) (i : ℕ) :=
  (C.d d i).hom.lTensor (C.X j)

def slotCycle (C : CellPages.Complex.{u}) (j d : ℕ) (x : slot C j d) : Prop :=
  (∃ y, Ld C j d (j-1) x = Rd C (j-1) (d+1) d y) ∧
  (∃ z, Rd C j d (d-1) x = Ld C (j+1) (d-1) j z)

lemma tensor_homotopy {J : CellPages.Complex.{u}} (E : HomotopyEquiv C J)
    (x : slot C j d) (h : slotCycle C j d x) :
    ∃ a b, TensorProduct.map (E.inv.f j).hom (E.inv.f d).hom
        (TensorProduct.map (E.hom.f j).hom (E.hom.f d).hom x) - x =
      Ld C (j+1) d j a + Rd C j (d+1) d b := by
  obtain ⟨⟨y,hy⟩,⟨z,hz⟩⟩ := h
  let F := E.hom ≫ E.inv
  let H := E.homotopyHomInvId
  let A (i l : ℕ) := (H.hom i l).hom
  have eq (i : ℕ) : (F.f i).hom =
      (A (i-1) i).comp (C.d i (i-1)).hom +
      (C.d (i+1) i).hom.comp (A i (i+1)) + LinearMap.id :=
    congrArg ModuleCat.Hom.hom (homotopyAt i E.hom E.inv H)
  have comm : (F.f d).hom.comp (C.d (d+1) d).hom =
      (C.d (d+1) d).hom.comp (F.f (d+1)).hom :=
    congrArg ModuleCat.Hom.hom (F.comm (d+1) d).symm
  refine ⟨TensorProduct.map (A j (j+1)) (F.f d).hom x +
      TensorProduct.map LinearMap.id (A (d-1) d) z,
    TensorProduct.map (A (j-1) j) (F.f (d+1)).hom y +
      TensorProduct.map LinearMap.id (A d (d+1)) x,?_⟩
  have ey := congrArg (TensorProduct.map (A (j-1) j) (F.f d).hom) hy
  have ez := congrArg (TensorProduct.map (LinearMap.id (R := ℤ) (M := C.X j)) (A (d-1) d)) hz
  simp only [Ld,Rd,LinearMap.rTensor,LinearMap.lTensor,TensorProduct.map_map,
    LinearMap.comp_id,LinearMap.id_comp,comm] at ey ez
  rw [TensorProduct.map_map]
  change TensorProduct.map (F.f j).hom (F.f d).hom x - x = _
  rw [eq j,TensorProduct.map_add_left,TensorProduct.map_add_left]
  simp only [LinearMap.add_apply,ey]
  have ed : TensorProduct.map (LinearMap.id (R := ℤ) (M := C.X j)) (F.f d).hom x =
      TensorProduct.map (C.d (j+1) j).hom (A (d-1) d) z +
      TensorProduct.map LinearMap.id ((C.d (d+1) d).hom.comp (A d (d+1))) x + x := by
    rw [eq d,TensorProduct.map_add_right,TensorProduct.map_add_right]
    simp only [LinearMap.add_apply,ez,TensorProduct.map_id,LinearMap.id_apply]
  rw [ed]
  simp only [Ld,Rd,LinearMap.rTensor,LinearMap.lTensor,map_add,TensorProduct.map_map,
    LinearMap.comp_id,LinearMap.id_comp]
  abel
end TensorHomotopy

lemma tensor_of_shuffle (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (e : j+d=n) (z : Chains ℤ (productSpace X X) n)
    (m : cellTensor X j d) (hm : slotCycle (CCell (emptyPair X)) j d m)
    (t : Total ℤ X X n) (ht : ((tensorComplex ℤ X X).d n (n-1)).hom t = 0)
    (he : TensorProduct.map (capProjection X j) (capProjection X d) (t ⟨(j,d),e⟩) =
      TensorProduct.map (E.hom.f j).hom (E.hom.f d).hom m)
    (ε : ℤˣ) (b : Chains ℤ (productSpace X X) (n+1))
    (hb : (ε : ℤ) • z - shuffle ℤ X X n t = boundary ℤ ℤ (productSpace X X) n b) :
    componentBoundary (m - (ε : ℤ) • awCells E e z) := by
  obtain ⟨u,hu⟩ := shuffle_aw_mod X t ht _ b hb
  have h := read_total_boundary E e u
  rw [← hu, Pi.sub_apply,map_sub,map_zsmul,Pi.smul_apply,map_zsmul] at h
  have h' := tensor_homotopy E m hm
  rw [← he,TensorProduct.map_map] at h'
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨p,q,hpq⟩ := h'
  refine ⟨-(a+p),-(b+q),?_⟩
  rw [map_neg,map_add,map_neg,map_add]
  change (ε : ℤ) • awCells E e z - TensorProduct.map (cellRead E j) (cellRead E d)
    (t ⟨(j,d),e⟩) = _ at hab

  have hy : TensorProduct.map (cellRead E j) (cellRead E d) (t ⟨(j,d),e⟩) - m =
      Ld (CCell (emptyPair X)) (j+1) d j p + Rd (CCell (emptyPair X)) j (d+1) d q := hpq
  unfold Ld Rd at hy
  rw [← neg_sub,← sub_add_sub_cancel ((ε : ℤ) • awCells E e z)
    (TensorProduct.map (cellRead E j) (cellRead E d) (t ⟨(j,d),e⟩)) m,hab,hy]
  abel


section Cross
variable (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
open Top03Specs.HomologyCrossProduct Top03Specs.RelativeHomologyKunneth
open Top03.Products.Expected (productPairMap)
open scoped DirectSum

lemma cross_split_open (P Q : OpenPair.{u}) (j d : ℕ) :
    ∃ l : H R (unionPair P.val Q.val) (j+d) →ₗ[R] H R P.val j ⊗[R] H R Q.val d, LinearMap.comp l (homologyCrossProduct R P.val Q.val j d) = LinearMap.id := by
  obtain ⟨M,T,⟨S⟩,_⟩ := Top03.Products.relativeHomologyKunneth.{0,u} R
  obtain ⟨r,hr⟩ := (((S.exact P Q (j+d)).split_tfae (S.injective_α P Q (j+d))
    (S.surjective_β P Q (j+d))).out 1 2).mp (S.splits P Q (j+d))
  let i : Diagonal (j+d) := ⟨(j,d),rfl⟩
  refine ⟨(DirectSum.component R _ (fun k : Diagonal (j+d) =>
    TensorSummand R P.val Q.val k.val) i).comp r,?_⟩
  rw [← S.α_product P Q j d,LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ r,hr,
    LinearMap.id_comp]
  apply LinearMap.ext
  intro x
  exact DirectSum.component.lof_self (M := fun k : Diagonal (j+d) => TensorSummand R P.val Q.val k.val) R i x

lemma cross_split_of_open {P Q : Pair.{u}} {A B : OpenPair.{u}} (j d : ℕ)
    (f : P ⟶ A.val) (g : Q ⟶ B.val)
    (s : H R A.val j →ₗ[R] H R P j) (t : H R B.val d →ₗ[R] H R Q d)
    (hs : s.comp (hMap R f j) = LinearMap.id) (ht : t.comp (hMap R g d) = LinearMap.id) :
    ∃ l : H R (unionPair P Q) (j+d) →ₗ[R] H R P j ⊗[R] H R Q d, LinearMap.comp l (homologyCrossProduct R P Q j d) = LinearMap.id := by
  obtain ⟨r,hr⟩ := cross_split_open R A B j d
  refine ⟨(TensorProduct.map s t).comp (r.comp (hMap R (productPairMap f g).unionMap (j+d))),?_⟩
  have hn := Top03.Products.homologyCrossProduct_natural R f g j d
  rw [LinearMap.comp_assoc,LinearMap.comp_assoc]
  erw [hn,← LinearMap.comp_assoc _ _ r,hr,LinearMap.id_comp,← TensorProduct.map_comp,hs,ht,
    TensorProduct.map_id]
end Cross

section Collar
open Top03Specs.HomologyCrossProduct Top03Specs.RelativeHomologyKunneth
open scoped unitInterval
def collar (n : ℕ) : OpenPair.{u} :=
  ⟨⟨(referenceDiskPair.{u} n).space, {x | (1:ℝ)/2 < ‖x.down.val‖}⟩,
    isOpen_lt continuous_const continuous_uliftDown.subtype_val.norm⟩

def widen (n : ℕ) : referenceDiskPair.{u} n ⟶ (collar n).val :=
  ⟨𝟙 _,by
    intro x hx
    change ‖x.down.val‖ = 1 at hx
    change (1:ℝ)/2 < ‖x.down.val‖
    rw [hx]; norm_num⟩

def den (t : I) (x : Disk n) : ℝ := max ‖x.val‖ (1-t.val/2)
lemma den_pos (t : I) (x : Disk n) : 0 < den t x :=
  lt_of_lt_of_le (by linarith [t.property.2] : 0 < 1-t.val/2) (le_max_right _ _)

def expandDisk (t : I) (x : Disk n) : Disk n :=
  ⟨(den t x)⁻¹ • x.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (den_pos t x)),inv_mul_le_iff₀ (den_pos t x),mul_one]
    exact le_max_left _ _⟩

def expandFamily (n : ℕ) : C(I × ULift.{u} (Disk n),ULift.{u} (Disk n)) :=
  ⟨fun z => ⟨expandDisk z.1 z.2.down⟩,by
    have h := (continuous_uliftDown.comp
      (continuous_snd : Continuous (Prod.snd : I × ULift.{u} (Disk n) → _))).subtype_val
    have k : Continuous (fun z : I × ULift.{u} (Disk n) => den z.1 z.2.down) :=
      h.norm.max (continuous_const.sub (continuous_fst.subtype_val.div_const _))
    exact continuous_uliftUp.comp (((k.inv₀ fun z => (den_pos _ _).ne').smul h).subtype_mk _)⟩

def retractCollar (n : ℕ) : (collar.{u} n).val ⟶ referenceDiskPair n :=
  ⟨TopCat.ofHom ⟨fun x => expandFamily n (1,x),
    (expandFamily n).continuous.comp (continuous_const.prodMk continuous_id)⟩,by
    intro x hx
    change (1:ℝ)/2 < ‖x.down.val‖ at hx
    change ‖(den 1 x.down)⁻¹ • x.down.val‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (den_pos _ _))]
    have e : den 1 x.down = ‖x.down.val‖ :=
      max_eq_left (by change 1-(1:ℝ)/2 ≤ _; linarith)
    rw [e,inv_mul_cancel₀ (by linarith)]⟩

lemma collar_split (n : ℕ) :
    (hMap ℤ (retractCollar.{u} n) n).comp (hMap ℤ (widen n) n) = LinearMap.id := by
  have Ht : P202Specs.PrismHomotopy.PairHomotopy (𝟙 (referenceDiskPair.{u} n))
      (widen n ≫ retractCollar n) := by
    refine ⟨⟨expandFamily n,?_,fun _ => rfl⟩,?_⟩
    · intro x
      have hx : ‖x.down.val‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using x.down.property
      have he : den 0 x.down = 1 := by simp [den,max_eq_right hx]
      change ULift.up (expandDisk 0 x.down) = x
      exact congrArg ULift.up (Subtype.ext (by change (den 0 x.down)⁻¹ • x.down.val = x.down.val; simp [he]))
    · intro t x
      have hx : ‖x.val.down.val‖ = 1 := x.property
      have he : den t x.val.down = 1 := by
        unfold den; rw [hx,max_eq_left (by linarith [t.property.1])]
      change ‖(den t x.val.down)⁻¹ • x.val.down.val‖ = 1
      simp [he,hx]
  have h := (P202.PrismHomotopy.relativeHomology ℤ ℤ Ht n).1
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_comp] at h
  exact congrArg ModuleCat.Hom.hom h.symm


attribute [local instance high] TensorProduct.instModule
def splitLinear {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    (f : M →ₗ[ℤ] N) := ∃ l : N →ₗ[ℤ] M, l.comp f = LinearMap.id

lemma disk_cross_split (j d : ℕ) :
    splitLinear (homologyCrossProduct ℤ (referenceDiskPair.{u} j) (referenceDiskPair d) j d) :=
  cross_split_of_open ℤ (A := collar j) (B := collar d) j d (widen j) (widen d)
    _ _ (collar_split j) (collar_split d)
end Collar

section DiskProduct
attribute [local instance high] TensorProduct.instModule
open Top03Specs.HomologyCrossProduct
abbrev boxPair (j d : ℕ) := unionPair (referenceDiskPair.{u} j) (referenceDiskPair d)
def joinDisks (j d : ℕ) :=
  (JointTopology.Bundles.Grass.Schubert.disk_product (show j+d=j+d from rfl)).choose

lemma inRim (x : Disk n) : ‖x.val‖ = 1 ↔ ¬ ‖x.val‖ < 1 := by
  have h : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  exact ⟨fun e => e.not_lt,fun k => h.antisymm (not_lt.mp k)⟩

lemma join_rim (x : Disk j) (y : Disk d) :
    ‖(joinDisks j d (x,y)).val‖ = 1 ↔ ‖x.val‖ = 1 ∨ ‖y.val‖ = 1 := by
  have h := (JointTopology.Bundles.Grass.Schubert.disk_product
    (show j+d=j+d from rfl)).choose_spec x y
  rw [inRim,inRim x,inRim y]
  exact (not_congr h).trans not_and_or

def boxIso (j d : ℕ) : boxPair.{u} j d ≅ referenceDiskPair (j+d) where
  hom := ⟨TopCat.ofHom ⟨fun z => ⟨joinDisks j d (z.1.down,z.2.down)⟩,
    continuous_uliftUp.comp ((joinDisks j d).continuous.comp
      ((continuous_uliftDown.comp continuous_fst).prodMk (continuous_uliftDown.comp continuous_snd)))⟩,
      fun z hz => (join_rim z.1.down z.2.down).mpr hz⟩
  inv := ⟨TopCat.ofHom ⟨fun z => (⟨((joinDisks j d).symm z.down).1⟩,
    ⟨((joinDisks j d).symm z.down).2⟩),by
      have h := (joinDisks j d).symm.continuous.comp
        (continuous_uliftDown : Continuous (ULift.down : ULift.{u} (Disk (j+d)) → _))
      exact (continuous_uliftUp.comp h.fst).prodMk (continuous_uliftUp.comp h.snd)⟩,by
        intro z hz
        apply (join_rim ((joinDisks j d).symm z.down).1 ((joinDisks j d).symm z.down).2).mp
        rw [Prod.mk.eta,Homeomorph.apply_symm_apply]
        exact hz⟩
  hom_inv_id := by
    apply PairMap.ext
    ext z
    exact congrArg (fun w : Disk j × Disk d => (ULift.up.{u} w.1,ULift.up.{u} w.2))
      ((joinDisks j d).symm_apply_apply (z.1.down,z.2.down))
  inv_hom_id := by
    apply PairMap.ext
    ext z
    exact congrArg ULift.up ((joinDisks j d).apply_symm_apply z.down)

lemma unit_of_functional {V : Type u} [AddCommGroup V] [Module ℤ V] (e : ℤ ≃ₗ[ℤ] V)
    (x : V) (f : V →ₗ[ℤ] ℤ) (h : f x = 1) :
    ∃ ε : ℤˣ, x = e (ε : ℤ) := by
  have p : e.symm x * f (e 1) = 1 := by
    rw [← smul_eq_mul,← map_zsmul,← map_zsmul,smul_eq_mul,mul_one,e.apply_symm_apply,h]
  exact ⟨⟨_,_,p,(mul_comm _ _).trans p⟩,(e.apply_symm_apply x).symm⟩

lemma disk_product_unit (ω : ∀ k, DiskOrientation.{u} k) (j d : ℕ) :
    ∃ ε : ℤˣ, (relativeHomologyFunctor ℤ ℤ ((j+d : ℕ) : ℤ)).map (boxIso j d).hom
      (homologyCrossProduct ℤ (referenceDiskPair j) (referenceDiskPair d) j d
        (ω j 1 ⊗ₜ[ℤ] ω d 1)) = ω (j+d) (ε : ℤ) := by
  obtain ⟨l,hl⟩ := disk_cross_split.{u} j d
  let F := relativeHomologyFunctor ℤ ℤ ((j+d : ℕ) : ℤ)
  let p := (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (ω j).symm.toLinearMap (ω d).symm.toLinearMap)
  refine unit_of_functional (ω (j+d)) _ (p.comp (l.comp (F.map (boxIso j d).inv).hom)) ?_
  let x := ω j 1 ⊗ₜ[ℤ] ω d 1
  have hx := LinearMap.congr_fun hl x
  have hi := (F.mapIso (boxIso j d)).toLinearEquiv.symm_apply_apply
    (homologyCrossProduct ℤ (referenceDiskPair j) (referenceDiskPair d) j d x)
  refine (congrArg (fun y => p (l y)) hi).trans ((congrArg p hx).trans ?_)
  change p x = 1
  simp [p,x]
end DiskProduct

section Rectangle
open Top03Specs.HomologyCrossProduct
lemma rectangle_degree (ω : ∀ k, DiskOrientation.{u} k) (j d : ℕ) :
    ∃ ε : ℤˣ, ∀ (a : CellAt X j) (b : CellAt X d)
      (f : boxPair.{u} j d ⟶ ProductSpec.layer X (j+d)),
      (∀ z, (f.map z).val = (characteristic X j a.val z.1.down,
        characteristic X d b.val z.2.down)) →
      coords ω ((relativeHomologyFunctor ℤ ℤ ((j+d : ℕ) : ℤ)).map f
        (homologyCrossProduct ℤ (referenceDiskPair j) (referenceDiskPair d) j d
          (ω j 1 ⊗ₜ[ℤ] ω d 1))) =
        Finsupp.single (rect rfl a b) (ε : ℤ) := by
  obtain ⟨ε,hε⟩ := disk_product_unit ω j d
  refine ⟨ε,?_⟩
  intro a b f hf
  let g := (boxIso j d).inv ≫ f
  have hg : Chart (rect rfl a b) g := fun t => hf ((boxIso j d).inv.map t)
  have he : (boxIso j d).hom ≫ g = f := by simp [g]
  rw [← he,CategoryTheory.Functor.map_comp]
  refine (congrArg (fun y => coords ω ((relativeHomologyFunctor ℤ ℤ ((j+d : ℕ) : ℤ)).map g y)) hε).trans ?_
  exact (productDiskCoordinates (X := X) (j+d) ω).2 _ g hg _
end Rectangle

section FilteredRepresentatives
open JointTopology.CellQuotients
open P202Specs.RelativeFundamentalClass.Triple
open CategoryTheory.Limits
abbrev stageX (X : TopCat.{u}) [CWStructure X] (n : ℕ) :=
  stagePair (emptyPair X) (n+1)
abbrev layerX (X : TopCat.{u}) [CWStructure X] (n : ℕ) :=
  JointTopology.CellQuotients.layer (emptyPair X) n

lemma projection_degree_map {P Q : Pair.{u}} (f : P ⟶ Q) (n : ℕ) :
    (projection (ordinaryFunctor ℤ ℤ) P).f (n : ℤ) ≫
      ((relativeFunctor (ordinaryFunctor ℤ ℤ)).map f).f (n : ℤ) ≫
      (ordinaryDegreeIso ℤ ℤ Q n).hom =
    (ordinaryNonnegativeIso ℤ ℤ P.space n).hom ≫ (chainMap ℤ ℤ f.map).f n ≫
      (projection (chainFunctor ℤ ℤ) Q).f n := by
  have h := congrArg (fun F => F.f (n : ℤ)) (projection_map (ordinaryFunctor ℤ ℤ) f)
  simp only [HomologicalComplex.comp_f] at h
  have e : ((ordinaryFunctor ℤ ℤ).map f.map).f (n : ℤ) ≫
      (ordinaryNonnegativeIso ℤ ℤ Q.space n).hom =
      (ordinaryNonnegativeIso ℤ ℤ P.space n).hom ≫ (chainMap ℤ ℤ f.map).f n := by
    change (HomologicalComplex.extendMap (chainMap ℤ ℤ f.map) (degreeEmbedding 0)).f _ ≫ _ = _
    rw [HomologicalComplex.extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by
      change (0 : ℤ) + n = n; omega)]
    simp [ordinaryNonnegativeIso]
  change _ ≫ (relativeMap (ordinaryFunctor ℤ ℤ) f).f _ ≫ _ = _
  rw [← Category.assoc,h,Category.assoc,P202.RelativeSingularChains.ordinary_degree,
    ← Category.assoc,e,Category.assoc]

lemma filtered_representative (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (hE : Filtered E.hom) (n : ℕ) (x : (CCell (emptyPair X)).X n) :
    ∃ (u : Chains ℤ (stageX X n).space n)
      (z : (ordinary ℤ ℤ (layerX X n)).cycles (n : ℤ)),
      capProjection X n (((chainMap ℤ ℤ (toUnion (emptyPair X) (n+1)).map).f n).hom u) =
        (E.hom.f n).hom x ∧
      ((projection (chainFunctor ℤ ℤ) (layerX X n)).f n).hom u =
        (ordinaryDegreeIso ℤ ℤ (layerX X n) n).hom.hom
          (((ordinary ℤ ℤ (layerX X n)).iCycles (n : ℤ)).hom z) ∧
      ((ordinary ℤ ℤ (layerX X n)).homologyπ (n : ℤ)).hom z = x := by
  obtain ⟨t,ht,z,hz,hπ⟩ := hE n
  let P := stageX X n
  let Q := layerX X n
  let p := (projection (ordinaryFunctor ℤ ℤ) P).f (n : ℤ)
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective p).mp inferInstance (t.hom x)
  let f := toUnion (emptyPair X) (n+1)
  let g : P ⟶ Q := tripleProjection (show P.subspace ⊆ Q.subspace from fun _ h => Or.inl h)
  refine ⟨(ordinaryNonnegativeIso ℤ ℤ P.space n).hom.hom w,z.hom x,?_,?_,?_⟩
  · have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (projection_degree_map f n).symm) w
    refine h.trans ?_
    rw [ht]
    exact congrArg (((relativeFunctor (ordinaryFunctor ℤ ℤ)).map f).f (n : ℤ) ≫
      (ordinaryDegreeIso ℤ ℤ _ n).hom).hom hw
  · have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (projection_degree_map g n).symm) w
    have hi : g.map = 𝟙 P.space := rfl
    rw [hi] at h
    have hid : chainMap ℤ ℤ (𝟙 P.space) = 𝟙 _ := (chainFunctor ℤ ℤ).map_id _
    rw [hid,HomologicalComplex.id_f,Category.id_comp] at h
    refine h.trans ?_
    apply congrArg (ordinaryDegreeIso ℤ ℤ Q n).hom.hom
    exact (congrArg (((relativeFunctor (ordinaryFunctor ℤ ℤ)).map g).f (n : ℤ)).hom hw).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hz) x)
  · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hπ) x
end FilteredRepresentatives

section RelativeBridge
open P202.Homology.CoefficientExtension
open Top03Specs.HomologyCrossProduct
open CategoryTheory.Limits
lemma extension_degree (P : Pair.{u}) (n : ℕ) (h : (degreeEmbedding 0).f n = (n : ℤ)) :
    (ordinaryRelativeExtensionIso ℤ ℤ P).hom.f (n : ℤ) ≫
      ((nonnegative ℤ ℤ P).extendXIso (degreeEmbedding 0) h).hom =
      (ordinaryDegreeIso ℤ ℤ P n).hom := by
  apply (cancel_epi ((projection (ordinaryFunctor ℤ ℤ) P).f (n : ℤ))).mp
  have hp := congrArg (fun F => F.f (n : ℤ)) (ordinaryRelativeExtensionIso_projection ℤ ℤ P)
  simp only [HomologicalComplex.comp_f] at hp
  rw [← Category.assoc,hp,P202.RelativeSingularChains.ordinary_degree,
    HomologicalComplex.extendMap_f _ _ h]
  simp [ordinaryNonnegativeIso]

lemma convert_cycle (P : Pair.{u}) (n : ℕ) (z : (ordinary ℤ ℤ P).cycles (n : ℤ)) :
    ∃ w : (nonnegative ℤ ℤ P).cycles n,
      ((nonnegative ℤ ℤ P).iCycles n).hom w =
        (ordinaryDegreeIso ℤ ℤ P n).hom.hom (((ordinary ℤ ℤ P).iCycles (n : ℤ)).hom z) ∧
      (homologyIso ℤ P n).inv.hom (((nonnegative ℤ ℤ P).homologyπ n).hom w) =
        ((ordinary ℤ ℤ P).homologyπ (n : ℤ)).hom z := by
  have h : (degreeEmbedding 0).f n = (n : ℤ) := by change (0:ℤ) + n = n; omega
  let K := nonnegative ℤ ℤ P
  let f := (ordinaryRelativeExtensionIso ℤ ℤ P).hom
  let g := cyclesMap f (n : ℤ) ≫ (K.extendCyclesIso (degreeEmbedding 0) h).hom
  refine ⟨g.hom z,?_,?_⟩
  · have he : g ≫ K.iCycles n = (ordinary ℤ ℤ P).iCycles (n : ℤ) ≫
        (ordinaryDegreeIso ℤ ℤ P n).hom := by
      unfold g
      rw [Category.assoc,extendCyclesIso_hom_iCycles,← Category.assoc,cyclesMap_i,
        Category.assoc,extension_degree]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) z
  · have he : g ≫ K.homologyπ n = (ordinary ℤ ℤ P).homologyπ (n : ℤ) ≫
        (homologyIso ℤ P n).hom := by
      unfold g
      rw [Category.assoc,← homologyπ_extendHomologyIso_hom,← Category.assoc,← homologyπ_naturality,
        Category.assoc]
      rfl
    have eq := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) z
    exact (congrArg (homologyIso ℤ P n).inv.hom eq).trans
      ((homologyIso ℤ P n).toLinearEquiv.symm_apply_apply _)
end RelativeBridge

open Top03Specs.HomologyCrossProduct
lemma filtered_disk (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (hE : Filtered E.hom) (n : ℕ) (a : CellAt X n) (ω : DiskOrientation.{u} n) :
    ∃ (u : Chains ℤ (stageX X n).space n)
      (w : (nonnegative ℤ ℤ (layerX X n)).cycles n),
      capProjection X n (((chainMap ℤ ℤ (JointTopology.CellQuotients.toUnion
        (emptyPair X) (n+1)).map).f n).hom u) =
        (E.hom.f n).hom (DeckSpec.diskClass (emptyPair X) n a ω) ∧
      ((nonnegative ℤ ℤ (layerX X n)).iCycles n).hom w =
        ((projection (chainFunctor ℤ ℤ) (layerX X n)).f n).hom u ∧
      (homologyIso ℤ (layerX X n) n).inv.hom
        (((nonnegative ℤ ℤ (layerX X n)).homologyπ n).hom w) =
          DeckSpec.diskClass (emptyPair X) n a ω := by
  obtain ⟨u,z,hu,hz,hx⟩ := filtered_representative E hE n (DeckSpec.diskClass (emptyPair X) n a ω)
  obtain ⟨w,hw,he⟩ := convert_cycle _ n z
  exact ⟨u,w,hu,hw.trans hz.symm,he.trans hx⟩

section StageRectangle
attribute [local instance high] TensorProduct.instModule
open JointTopology.CellQuotients
open Top03.Products.Expected (productPairMap)
omit [Finite (Σ k, Cell X k)] in
lemma stage_product {x y : X} (hx : x ∈ stage (emptyPair X) j)
    (hy : y ∈ stage (emptyPair X) d) (hn : j+d ≤ n+1) :
    (x,y) ∈ @skeletonLT (X × X) _ (rectangles X) n := by
  have he : (emptyPair X).carrier = ∅ := by simp [Subcomplex.carrier,emptyPair]
  rw [stage,he,Set.empty_union] at hx hy
  obtain ⟨p,hp,u⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨q,hq,v⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp u
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp v
  let c : Rect X (p+q) := ⟨(⟨p,a⟩,⟨q,b⟩),rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨p+q,by omega,Set.mem_iUnion.mpr ⟨c,
    (Product.open_eq c).symm ▸ (show (x,y) ∈ openCell X p a ×ˢ openCell X q b from ⟨ha,hb⟩)⟩⟩

def stageBox (X : TopCat.{u}) [CWStructure X] (j d : ℕ) :
    unionPair (layerX X j) (layerX X d) ⟶ ProductSpec.layer X (j+d) where
  map := TopCat.ofHom ⟨fun z => ⟨(z.1.val,z.2.val),
    stage_product z.1.property z.2.property (by omega)⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  mapsTo := by
    intro z hz
    change z.1.val ∈ stage (emptyPair X) j ∨ z.2.val ∈ stage (emptyPair X) d at hz
    rcases hz with h | h
    · exact stage_product h z.2.property (by omega)
    · exact stage_product z.1.property h (by omega)

lemma stage_rectangle_degree (ω : ∀ k, DiskOrientation.{u} k) (j d : ℕ) :
    ∃ ε : ℤˣ, ∀ (a : CellAt X j) (b : CellAt X d),
      coords ω ((relativeHomologyFunctor ℤ ℤ ((j+d : ℕ) : ℤ)).map (stageBox X j d)
        (homologyCrossProduct ℤ (layerX X j) (layerX X d) j d
          (DeckSpec.diskClass (emptyPair X) j a (ω j) ⊗ₜ[ℤ]
           DeckSpec.diskClass (emptyPair X) d b (ω d)))) =
        Finsupp.single (rect rfl a b) (ε : ℤ) := by
  obtain ⟨ε,hε⟩ := rectangle_degree (X := X) ω j d
  refine ⟨ε,?_⟩
  intro a b
  let f := diskMap (emptyPair X) j a
  let g := diskMap (emptyPair X) d b
  let t := (productPairMap f g).unionMap
  have h := hε a b (t ≫ stageBox X j d) (fun _ => rfl)
  rw [CategoryTheory.Functor.map_comp] at h
  have he := LinearMap.congr_fun (Top03.Products.homologyCrossProduct_natural ℤ f g j d)
    (ω j 1 ⊗ₜ[ℤ] ω d 1)
  exact (congrArg (fun y => coords ω ((relativeHomologyFunctor ℤ ℤ ((j+d : ℕ) : ℤ)).map
    (stageBox X j d) y)) he.symm).trans h
end StageRectangle

section SingularRectangles
open Top03.Products
open Top03Specs.TensorQuotient (tensorProjection)
open private shuffle_project tensorMap_entry from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct

lemma cross_of_chains (P Q : Pair.{u}) (j d : ℕ) (x : Chains ℤ P.space j)
    (y : Chains ℤ Q.space d) (a : (nonnegative ℤ ℤ P).cycles j) (b : (nonnegative ℤ ℤ Q).cycles d)
    (ha : (nonnegative ℤ ℤ P).iCycles j a = (projection (chainFunctor ℤ ℤ) P).f j x)
    (hb : (nonnegative ℤ ℤ Q).iCycles d b = (projection (chainFunctor ℤ ℤ) Q).f d y) :
    ∃ w : (nonnegative ℤ ℤ (unionPair P Q)).cycles (j+d),
      (nonnegative ℤ ℤ (unionPair P Q)).iCycles (j+d) w =
        (projection (chainFunctor ℤ ℤ) (unionPair P Q)).f (j+d)
          (P202.ShuffleChains.shuffleComponent ℤ P.space Q.space j d (x ⊗ₜ[ℤ] y)) ∧
      Top03Specs.HomologyCrossProduct.homologyCrossProduct ℤ P Q j d
        ((homologyIso ℤ P j).inv ((nonnegative ℤ ℤ P).homologyπ j a) ⊗ₜ[ℤ]
         (homologyIso ℤ Q d).inv ((nonnegative ℤ ℤ Q).homologyπ d b)) =
        (homologyIso ℤ (unionPair P Q) (j+d)).inv
          ((nonnegative ℤ ℤ (unionPair P Q)).homologyπ (j+d) w) := by
  obtain ⟨e⟩ := (relativeEZ ℤ).1
  obtain ⟨w,hw,he⟩ := homologyCrossProduct_represents ℤ e P Q j d a b
  refine ⟨w,?_,he⟩
  have hs := CategoryTheory.congr_fun
    (congrArg (fun s => s.f (j+d)) (shuffle_project ℤ relativeEZ e P Q))
    (tensorEntry ℤ (K := complex ℤ ℤ P.space) (L := complex ℤ ℤ Q.space) j d x y)
  change (shuffleNonnegative ℤ e P Q).f _ ((tensorProjection ℤ P Q).f _ _) =
    (projection (chainFunctor ℤ ℤ) (unionPair P Q)).f _
      ((P202.EilenbergZilber.comparison ℤ P.space Q.space).fromTensor.f _ _) at hs
  rw [tensorMap_entry] at hs
  erw [hw,ha,hb]
  refine hs.trans (congrArg (fun z => (projection (chainFunctor ℤ ℤ)
    (unionPair P Q)).f (j+d) z) ?_)
  exact P202.ShuffleBoundary.shuffle_single ℤ P.space Q.space (j+d) ⟨(j,d),rfl⟩ (x ⊗ₜ[ℤ] y)
end SingularRectangles

section StageShuffle
attribute [local instance high] TensorProduct.instModule

def diskRepresentative (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (hE : Filtered E.hom) (ω : ∀ k, DiskOrientation.{u} k) (n : ℕ) (a : CellAt X n) :=
  (filtered_disk E hE n a (ω n)).choose

abbrev boxStage (X : TopCat.{u}) [CWStructure X] (j d : ℕ) :=
  unionPair (layerX X j) (layerX X d)

end StageShuffle

section TotalComparison
open P202.ThomClass
abbrev cellsC (X : TopCat.{u}) [CWStructure X] := CCell (emptyPair X)
abbrev cellTotal (X : TopCat.{u}) [CWStructure X] :=
  totalTensorComplex ℤ (cellsC X) (cellsC X)

def absoluteIso (X : TopCat.{u}) [CWStructure X] :
    complex ℤ ℤ X ≅ Sing (emptyPair X) := by
  let f := projection (chainFunctor ℤ ℤ) (LocalComparison.pair X)
  haveI (k : ℕ) : IsIso (f.f k) := by
    let B := LocalComparison.basis X k
    have h : (f.f k).hom = B.repr.symm.toLinearMap := by
      apply Finsupp.lhom_ext'
      intro s
      apply LinearMap.ext_ring
      change (f.f k).hom (Finsupp.single s 1) = B.repr.symm (Finsupp.single s 1)
      rw [B.repr_symm_single_one]
      exact (LocalComparison.basis_eq s).symm
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (show Function.Bijective (f.f k).hom by
      rw [h]; exact B.repr.symm.bijective)
  haveI : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact asIso f

def forward (E : HomotopyEquiv (cellsC X) (Sing (emptyPair X))) :
    cellsC X ⟶ complex ℤ ℤ X := E.hom ≫ (absoluteIso X).inv

lemma forward_proj (E : HomotopyEquiv (cellsC X) (Sing (emptyPair X))) (j : ℕ) :
    (capProjection X j).comp ((forward E).f j).hom = (E.hom.f j).hom := by
  have h : forward E ≫ (absoluteIso X).hom = E.hom := by simp [forward]
  exact congrArg (fun f => (f.f j).hom) h

lemma forward_disk (E : HomotopyEquiv (cellsC X) (Sing (emptyPair X)))
    (hE : Filtered E.hom) (ω : ∀ k, DiskOrientation.{u} k) (n : ℕ) (a : CellAt X n) :
    ((forward E).f n).hom (DeckSpec.diskClass (emptyPair X) n a (ω n)) =
      ((chainMap ℤ ℤ (JointTopology.CellQuotients.toUnion (emptyPair X) (n+1)).map).f n).hom
        (diskRepresentative E hE ω n a) := by
  obtain ⟨w,h,_,_⟩ := (filtered_disk E hE n a (ω n)).choose_spec
  apply (ModuleCat.mono_iff_injective ((absoluteIso X).hom.f n)).mp inferInstance
  exact (LinearMap.congr_fun (forward_proj E n) _).trans h.symm

abbrev toTotal (E : HomotopyEquiv (cellsC X) (Sing (emptyPair X))) :
    cellTotal X ⟶ tensorComplex ℤ X X := totalTensorMap ℤ (forward E) (forward E)
abbrev toProduct (E : HomotopyEquiv (cellsC X) (Sing (emptyPair X))) :
    cellTotal X ⟶ complex ℤ ℤ (productSpace X X) :=
  toTotal E ≫ (P202.EilenbergZilber.comparison ℤ X X).fromTensor

lemma slot_cycle_of_total (K : CellPages.Complex.{u}) (e : j+d=n)
    (x : TensorTotal ℤ K K n) (h : ∀ i, ((totalTensorComplex ℤ K K).d n i).hom x = 0) :
    slotCycle K j d (x ⟨(j,d),e⟩) := by
  constructor
  · cases j with
    | zero =>
      refine ⟨0,?_⟩
      simp [Ld]
    | succ j =>
      cases (show j+d+1=n by omega)
      have p := h (j+d)
      simp only [totalTensorComplex,ChainComplex.of_d] at p
      change tensorTotalBoundary ℤ K K (j+d) x = 0 at p
      have q := congrFun p ⟨(j,d),rfl⟩
      refine ⟨-((-1 : ℤ)^j • x ⟨(j,d+1),by dsimp; omega⟩),?_⟩
      rw [map_neg,map_zsmul]
      exact eq_neg_of_add_eq_zero_left q
  · cases d with
    | zero =>
      refine ⟨0,?_⟩
      simp [Rd]
    | succ d =>
      cases (show j+d+1=n by omega)
      have p := h (j+d)
      simp only [totalTensorComplex,ChainComplex.of_d] at p
      change tensorTotalBoundary ℤ K K (j+d) x = 0 at p
      have q := congrFun p ⟨(j,d),rfl⟩
      let y := x ⟨(j+1,d),by dsimp; omega⟩
      change Ld K (j+1) d j y + (-1 : ℤ)^j • Rd K j (d+1) d (x ⟨(j,d+1),rfl⟩) = 0 at q
      rcases neg_one_pow_eq_or ℤ j with hs|hs
      · refine ⟨-y,?_⟩
        rw [hs,one_zsmul] at q
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_right q
      · refine ⟨y,?_⟩
        rw [hs,neg_one_zsmul,← sub_eq_add_neg,sub_eq_zero] at q
        exact q.symm
end TotalComparison

open P202.ThomClass
lemma tensor_of_total (E : HomotopyEquiv (cellsC X) (Sing (emptyPair X)))
    (e : j+d=n) (z : Chains ℤ (productSpace X X) n)
    (x : TensorTotal ℤ (cellsC X) (cellsC X) n)
    (hx : ∀ i, ((cellTotal X).d n i).hom x = 0)
    (ε : ℤˣ) (b : Chains ℤ (productSpace X X) (n+1))
    (hb : (ε : ℤ) • z - (show Chains ℤ (productSpace X X) n from ((toProduct E).f n).hom x) = boundary ℤ ℤ (productSpace X X) n b) :
    componentBoundary (x ⟨(j,d),e⟩ - (ε : ℤ) • awCells E e z) := by
  refine tensor_of_shuffle E e z _ (slot_cycle_of_total (cellsC X) e x hx)
    (((toTotal E).f n).hom x) ?_ ?_ ε b hb
  · have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((toTotal E).comm n (n-1))) x
    exact h.trans ((congrArg ((toTotal E).f (n-1)).hom (hx _)).trans (map_zero _))
  · change TensorProduct.map (capProjection X j) (capProjection X d)
      (TensorProduct.map ((forward E).f j).hom ((forward E).f d).hom (x ⟨(j,d),e⟩)) = _
    erw [TensorProduct.map_map,forward_proj,forward_proj]
/-! Assemble the product layers using all bidegrees at once.  Each disk
basis vector carries the unit of its own bidegree. -/
namespace Assembly
open P202.Homology.CoefficientExtension
open P202.Homology.CellularComparison
open P202Specs.ShuffleModel
attribute [local instance high] TensorProduct.instModule
variable (ω : ∀ k, DiskOrientation.{u} k)
abbrev TT (X : TopCat.{u}) [CWStructure X] (n : ℕ) :=
  TensorTotal ℤ (cellsC X) (cellsC X) n

def sign (X : TopCat.{u}) [CWStructure X] [Finite (Σ k, Cell X k)] (j d : ℕ) :=
  (stage_rectangle_degree (X := X) ω j d).choose

def prodBasis {R : Type} [CommRing R] {A B : ModuleCat.{u} R} {I J : Type u}
    (a : Module.Basis I R A) (b : Module.Basis J R B) :
    Module.Basis (I × J) R (A ⊗[R] B) := a.tensorProduct b

lemma prodBasis_eq {R : Type} [CommRing R] {A B : ModuleCat.{u} R} {I J : Type u}
    (a : Module.Basis I R A) (b : Module.Basis J R B) (i : I) (j : J) :
    prodBasis a b (i,j) = a i ⊗ₜ[R] b j := Module.Basis.tensorProduct_apply a b i j

def basis (X : TopCat.{u}) [CWStructure X] (j d : ℕ) :
    Module.Basis (CellAt X j × CellAt X d) ℤ (cellTensor X j d) :=
  prodBasis (Incidence.basis ω X j) (Incidence.basis ω X d)

lemma basis_eq (a : CellAt X j) (b : CellAt X d) :
    basis ω X j d (a,b) = DeckSpec.diskClass (emptyPair X) j a (ω j) ⊗ₜ[ℤ]
      DeckSpec.diskClass (emptyPair X) d b (ω d) := by
  rw [basis,prodBasis_eq,Incidence.basis_disk,Incidence.basis_disk]

/-- Inverse orientation change from relative product coordinates to the
total tensor of the two cellular chain complexes. -/
def expand (q : Rect X n → ℤ) : TT X n := fun i =>
  letI := cellList X i.val.1
  letI := cellList X i.val.2
  ((sign ω X i.val.1 i.val.2)⁻¹ : ℤˣ).val •
    ∑ a : CellAt X i.val.1, ∑ b : CellAt X i.val.2,
      q (rect i.property a b) • basis ω X _ _ (a,b)

lemma expand_add (q r : Rect X n → ℤ) :
    expand ω (q+r) = expand ω q + expand ω r := by
  funext i
  simp only [expand,Pi.add_apply,add_zsmul,Finset.sum_add_distrib,zsmul_add]

lemma expand_zero : expand ω (0 : Rect X n → ℤ) = 0 := by
  funext i
  simp [expand,zsmul_zero]

def unpack (t : TT X n) (r : Rect X n) : ℤ :=
  let i : Diagonal n := ⟨(r.val.1.1,r.val.2.1),r.property.symm⟩
  (sign ω X r.val.1.1 r.val.2.1 : ℤˣ).val *
    (basis ω X _ _).repr (t i) (⟨r.val.1.2,fun h => h.elim⟩,⟨r.val.2.2,fun h => h.elim⟩)

lemma zsum {A I : Type*} [AddCommGroup A] (k : ℤ) (s : Finset I) (f : I → A) :
    k • (∑ i ∈ s, f i) = ∑ i ∈ s, k • f i := Finset.smul_sum

lemma expand_unpack (t : TT X n) : expand ω (unpack ω t) = t := by
  funext i
  letI := cellList X i.val.1
  letI := cellList X i.val.2
  let B := basis ω X i.val.1 i.val.2
  let u := sign ω X i.val.1 i.val.2
  change (↑u⁻¹ : ℤ) • (∑ a, ∑ b, (u.val * B.repr (t i) (a,b)) • B (a,b)) = t i
  rw [← Fintype.sum_prod_type' (fun a b => (u.val * B.repr (t i) (a,b)) • B (a,b))]
  have h : (∑ z, B.repr (t i) z • B z) = t i := by
    convert B.sum_repr (t i) using 1
    exact Finset.sum_congr rfl fun z _ => (int_smul_eq_zsmul _ _ _).symm
  simp only [mul_smul]
  rw [← zsum]
  rw [← mul_zsmul,Units.inv_mul,one_zsmul,h]

lemma rect_inj (a a' : CellAt X j) (b b' : CellAt X d) :
    rect rfl a b = rect rfl a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have hh := congrArg Subtype.val h
    exact ⟨Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst hh)).2),
      Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd hh)).2)⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma expand_one (a : CellAt X j) (b : CellAt X d) (m : ℤ) :
    expand ω (Pi.single (rect rfl a b) m) =
      (((sign ω X j d)⁻¹ : ℤˣ).val * m) •
        (Pi.single (⟨(j,d),rfl⟩ : Diagonal (j+d)) (basis ω X j d (a,b)) : TT X (j+d)) := by
  funext i
  rw [Pi.smul_apply]
  by_cases h : i = ⟨(j,d),rfl⟩
  · subst i
    rw [Pi.single_eq_same, mul_smul]
    simp [expand,Pi.single_apply,rect_inj,ite_smul,ite_and]
  · rw [Pi.single_eq_of_ne h,zsmul_zero]
    have ne (x : CellAt X i.val.1) (y : CellAt X i.val.2) :
        rect i.property x y ≠ rect rfl a b :=
      fun k => h (Subtype.ext (congrArg (fun r : Rect X (j+d) => (r.val.1.1,r.val.2.1)) k))
    simp only [expand,Pi.single_eq_of_ne (ne _ _),zero_zsmul,Finset.sum_const_zero,zsmul_zero]


abbrev piC (P : Pair.{u}) := projection (chainFunctor ℤ ℤ) P
abbrev nc (P : Pair.{u}) := nonnegative ℤ ℤ P
abbrev cl (P : Pair.{u}) (n : ℕ) :=
  ((nc P).homologyπ n ≫ (homologyIso ℤ P n).inv).hom

def HasClass (P : Pair.{u}) (n : ℕ) (x : Chains ℤ P.space n)
    (r : relativeHomology ℤ ℤ P (n : ℤ)) : Prop :=
  ∃ w : (nc P).cycles n, ((nc P).iCycles n).hom w = ((piC P).f n).hom x ∧ cl P n w = r

lemma class_map {P Q : Pair.{u}} (f : P ⟶ Q) (x : Chains ℤ P.space n)
    (r : relativeHomology ℤ ℤ P (n : ℤ)) (h : HasClass P n x r) :
    HasClass Q n (((chainMap ℤ ℤ f.map).f n).hom x)
      ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f r) := by
  obtain ⟨w,hw,rfl⟩ := h
  let g := relativeMap (chainFunctor ℤ ℤ) f
  refine ⟨(cyclesMap g n).hom w,?_,?_⟩
  · have he := congrArg (fun F => F.f n) (projection_map (chainFunctor ℤ ℤ) f)
    simp only [HomologicalComplex.comp_f] at he
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i g n)) w).trans ?_
    exact (congrArg (g.f n).hom hw).trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) x)
  · have q : cyclesMap g n ≫ (nc Q).homologyπ n ≫ (homologyIso ℤ Q n).inv =
        (nc P).homologyπ n ≫ (homologyIso ℤ P n).inv ≫
          (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f := by
      apply (cancel_mono (homologyIso ℤ Q n).hom).mp
      simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
      rw [← homologyπ_naturality]
      have hn : (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f ≫ (homologyIso ℤ Q n).hom =
          (homologyIso ℤ P n).hom ≫ homologyMap g n :=
        ordinaryRelativeHomologyIso_natural ℤ ℤ f n
      rw [hn,Iso.inv_hom_id_assoc]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom q) w

abbrev bd (W : TopCat.{u}) (n : ℕ) : Chains ℤ W (n+1) →ₗ[ℤ] Chains ℤ W n := boundary ℤ ℤ W n

abbrev push {W Y : TopCat.{u}} (f : W ⟶ Y) (n : ℕ) :
    Chains ℤ W n →ₗ[ℤ] Chains ℤ Y n := ((chainMap ℤ ℤ f).f n).hom

lemma push_comp {W Y Z : TopCat.{u}} (f : W ⟶ Y) (g : Y ⟶ Z) (x : Chains ℤ W n) :
    push g n (push f n x) = push (f ≫ g) n x := by
  unfold push
  rw [P202.SingularChains.chainMap_comp]
  rfl

lemma push_d {W Y : TopCat.{u}} (f : W ⟶ Y) (x : Chains ℤ W (n+1)) :
    boundary ℤ ℤ Y n (push f (n+1) x) = push f n (boundary ℤ ℤ W n x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((chainMap ℤ ℤ f).comm (n+1) n)) x

lemma zero_class (P : Pair.{u}) (x : Chains ℤ P.space n) (h : HasClass P n x 0) :
    ∃ (b : Chains ℤ P.space (n+1)) (a : Chains ℤ P.sub n),
      x - bd P.space n b = push P.inclusion n a := by
  obtain ⟨w,hw,hz⟩ := h
  have hz' : (nc P).homologyπ n w = 0 := by
    apply (ModuleCat.mono_iff_injective (homologyIso ℤ P n).inv).mp inferInstance
    rw [map_zero]
    exact hz
  obtain ⟨t,ht⟩ := (CollapseOrientation.homologyKernel (nc P) (n+1) n
    ((ComplexShape.down ℕ).prev_eq' (by simp)) w).mp hz'
  obtain ⟨b,hb⟩ := (ModuleCat.epi_iff_surjective ((piC P).f (n+1))).mp inferInstance t
  have e : ((piC P).f n).hom (bd P.space n b) = ((piC P).f n).hom x := by
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((piC P).comm (n+1) n)) b).symm.trans ?_
    exact (congrArg ((nc P).d (n+1) n).hom hb).trans (ht.trans hw)
  have he := (P202.RelativeSingularChains.sequence_shortExact (chainFunctor ℤ ℤ) P n).exact
  obtain ⟨a,ha⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp he
    (x - bd P.space n b) (by
      change ((piC P).f n).hom (x - bd P.space n b) = 0
      rw [map_sub,e,sub_self])
  exact ⟨b,a,ha.symm⟩

lemma boundary_class (P : Pair.{u}) (x : Chains ℤ P.space n)
    (r : relativeHomology ℤ ℤ P (n : ℤ)) (h : HasClass P n x r)
    (b : Chains ℤ P.space (n+1)) (hb : x = bd P.space n b) : r = 0 := by
  obtain ⟨w,hw,rfl⟩ := h
  have hz : ((nc P).homologyπ n).hom w = 0 := by
    apply (CollapseOrientation.homologyKernel (nc P) (n+1) n
      ((ComplexShape.down ℕ).prev_eq' (by simp)) w).mpr
    refine ⟨((piC P).f (n+1)).hom b,?_⟩
    rw [hw,hb]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((piC P).comm (n+1) n)) b
  change (homologyIso ℤ P n).inv.hom (((nc P).homologyπ n).hom w) = 0
  rw [hz,map_zero]

lemma fill {W : TopCat.{u}} (h : CategoryTheory.Limits.IsZero
    (P202Specs.SingularChains.homology ℤ ℤ W (n : ℤ)))
    (x : Chains ℤ W n) (hx : ∀ i, ((complex ℤ ℤ W).d n i).hom x = 0) :
    ∃ b, bd W n b = x := by
  let z : PDSpec.cycles (X := W) ∅ n := ⟨x,(CollapseOrientation.memCycle x).mpr hx⟩
  apply (CollapseOrientation.null_iff z).mp
  apply (CollapseOrientation.integral W n).e.injective
  exact (ModuleCat.subsingleton_of_isZero h).elim _ _

lemma lift_image {W : TopCat.{u}} (P : Pair.{u}) (f : W ⟶ P.space)
    (z : (K W).cycles (n : ℤ)) :
    HasClass P n
      (push f n ((ordinaryNonnegativeIso ℤ ℤ W n).hom.hom (((K W).iCycles (n : ℤ)).hom z)))
      (homologyMap ((ordinaryFunctor ℤ ℤ).map f ≫ projection (ordinaryFunctor ℤ ℤ) P)
        (n : ℤ) (((K W).homologyπ (n : ℤ)).hom z)) := by
  let F := (ordinaryFunctor ℤ ℤ).map f ≫ projection (ordinaryFunctor ℤ ℤ) P
  obtain ⟨w,hw,he⟩ := convert_cycle P n ((cyclesMap F (n : ℤ)).hom z)
  refine ⟨w,hw.trans ?_,he.trans ?_⟩
  · have eq : F.f (n : ℤ) ≫ (ordinaryDegreeIso ℤ ℤ P n).hom =
        (ordinaryNonnegativeIso ℤ ℤ W n).hom ≫ (chainMap ℤ ℤ f).f n ≫ (piC P).f n := by
      unfold F
      rw [HomologicalComplex.comp_f,Category.assoc,P202.RelativeSingularChains.ordinary_degree]
      change (HomologicalComplex.extendMap (chainMap ℤ ℤ f) (degreeEmbedding 0)).f _ ≫ _ = _
      rw [HomologicalComplex.extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by
        change (0 : ℤ) + n = n; omega)]
      simp [ordinaryNonnegativeIso,piC]
    have hh := cyclesMap_i_assoc F (n : ℤ) (ordinaryDegreeIso ℤ ℤ P n).hom
    rw [eq] at hh
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) z
  · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (homologyπ_naturality F (n : ℤ)).symm) z

lemma shuffle_fixed (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (hE : Filtered E.hom) (ω : ∀ k, DiskOrientation.{u} k) (j d : ℕ) :
    ∀ (a : CellAt X j) (b : CellAt X d),
      ∃ w : (nonnegative ℤ ℤ (boxStage X j d)).cycles (j+d),
      (nonnegative ℤ ℤ (boxStage X j d)).iCycles (j+d) w =
        (projection (chainFunctor ℤ ℤ) (boxStage X j d)).f (j+d)
          (P202.ShuffleChains.shuffleComponent ℤ (stageX X j).space (stageX X d).space j d
            (diskRepresentative E hE ω j a ⊗ₜ[ℤ] diskRepresentative E hE ω d b)) ∧
      coords ω ((relativeHomologyFunctor ℤ ℤ ((j+d : ℕ) : ℤ)).map (stageBox X j d)
        ((homologyIso ℤ (boxStage X j d) (j+d)).inv
          ((nonnegative ℤ ℤ (boxStage X j d)).homologyπ (j+d) w))) =
        Finsupp.single (rect rfl a b) (sign ω X j d : ℤ) := by
  let ε := (stage_rectangle_degree (X := X) ω j d).choose
  have hε := (stage_rectangle_degree (X := X) ω j d).choose_spec

  intro a b
  obtain ⟨s,_,hs,hx⟩ := (filtered_disk E hE j a (ω j)).choose_spec
  obtain ⟨t,_,ht,hy⟩ := (filtered_disk E hE d b (ω d)).choose_spec
  obtain ⟨w,hw,he⟩ := cross_of_chains (layerX X j) (layerX X d) j d
    (diskRepresentative E hE ω j a) (diskRepresentative E hE ω d b) s t hs ht
  refine ⟨w,hw,?_⟩
  have h := hε a b
  rw [← hx,← hy] at h
  refine (congrArg (fun u => coords ω
    ((relativeHomologyFunctor ℤ ℤ ((j+d : ℕ) : ℤ)).map (stageBox X j d) u)) he.symm).trans h

abbrev stageIncl (X : TopCat.{u}) [CWStructure X] (n : ℕ) :
    (ProductSpec.layer X n).space ⟶ productSpace X X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

variable (E : HomotopyEquiv (cellsC X) (Sing (emptyPair X)))
abbrev realize (n : ℕ) : TT X n →+ Chains ℤ (productSpace X X) n :=
  ((toProduct E).f n).hom.toAddMonoidHom

def unitTensor (a : CellAt X j) (b : CellAt X d) : TT X (j+d) :=
  Pi.single (⟨(j,d),rfl⟩ : Diagonal (j+d)) (basis ω X j d (a,b))

lemma realize_unit (hE : Filtered E.hom) (a : CellAt X j) (b : CellAt X d) :
    realize E (j+d) (unitTensor ω a b) =
      push ((stageBox X j d).map ≫ stageIncl X (j+d)) (j+d)
        (P202.ShuffleChains.shuffleComponent ℤ (stageX X j).space (stageX X d).space j d
          (diskRepresentative E hE ω j a ⊗ₜ[ℤ] diskRepresentative E hE ω d b)) := by
  let f := (JointTopology.CellQuotients.toUnion (emptyPair X) (j+1)).map
  let g := (JointTopology.CellQuotients.toUnion (emptyPair X) (d+1)).map
  have he := LinearMap.congr_fun (P202.ShuffleChains.component_natural ℤ f g j d)
    (diskRepresentative E hE ω j a ⊗ₜ[ℤ] diskRepresentative E hE ω d b)
  refine Eq.trans ?_ he.symm
  change shuffle ℤ X X (j+d)
    (tensorTotalMap ℤ (forward E) (forward E) (j+d) (unitTensor ω a b)) = _
  have hh : tensorTotalMap ℤ (forward E) (forward E) (j+d) (unitTensor ω a b) =
      Pi.single (⟨(j,d),rfl⟩ : Diagonal (j+d))
        (push f j (diskRepresentative E hE ω j a) ⊗ₜ[ℤ]
         push g d (diskRepresentative E hE ω d b)) := by
    funext i
    change TensorProduct.map ((forward E).f i.val.1).hom ((forward E).f i.val.2).hom
      (unitTensor ω a b i) = _
    by_cases h : i = ⟨(j,d),rfl⟩
    · subst i
      unfold unitTensor
      rw [Pi.single_eq_same,Pi.single_eq_same,basis_eq,TensorProduct.map_tmul]
      exact congrArg₂ (fun s t => s ⊗ₜ[ℤ] t) (forward_disk E hE ω j a) (forward_disk E hE ω d b)
    · unfold unitTensor
      rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]
  rw [hh]
  exact P202.ShuffleBoundary.shuffle_single ℤ X X (j+d) ⟨(j,d),rfl⟩ _


/-- Realization in the absolute skeleton with prescribed relative coordinates. -/
def Good (q : Rect X n → ℤ) (t : TT X n) : Prop :=
  ∃ (y : Chains ℤ (ProductSpec.layer X n).space n) (r : Rel X n),
    push (stageIncl X n) n y = realize E n t ∧
    HasClass (ProductSpec.layer X n) n y r ∧ ∀ a, coords ω r a = q a

lemma good_add {q s : Rect X n → ℤ} {t u : TT X n}
    (ht : Good ω E q t) (hu : Good ω E s u) : Good ω E (q+s) (t+u) := by
  obtain ⟨y,r,hy,⟨w,hw,rfl⟩,hr⟩ := ht
  obtain ⟨z,p,hz,⟨v,hv,rfl⟩,hp⟩ := hu
  refine ⟨y+z,_,?_,⟨w+v,?_,rfl⟩,?_⟩
  · rw [map_add,hy,hz,map_add]
  · rw [map_add,hw,hv,map_add]
  · intro a
    rw [map_add,map_add,Finsupp.add_apply,hr,hp,Pi.add_apply]

lemma good_smul {q : Rect X n → ℤ} {t : TT X n}
    (ht : Good ω E q t) (m : ℤ) : Good ω E (m • q) (m • t) := by
  obtain ⟨y,r,hy,⟨w,hw,rfl⟩,hr⟩ := ht
  refine ⟨m • y,_,?_,⟨m • w,?_,rfl⟩,?_⟩
  · rw [map_zsmul,hy,map_zsmul]
  · rw [map_zsmul,hw,map_zsmul]
  · intro a
    rw [map_zsmul,map_zsmul,Finsupp.smul_apply,hr,Pi.smul_apply]

lemma good_unit (hE : Filtered E.hom) (a : CellAt X j) (b : CellAt X d) :
    Good ω E (Pi.single (rect rfl a b) (sign ω X j d : ℤ)) (unitTensor ω a b) := by
  obtain ⟨w,hw,hc⟩ := shuffle_fixed E hE ω j d a b
  let y := P202.ShuffleChains.shuffleComponent ℤ (stageX X j).space (stageX X d).space j d
    (diskRepresentative E hE ω j a ⊗ₜ[ℤ] diskRepresentative E hE ω d b)
  refine ⟨push (stageBox X j d).map (j+d) y,_,?_,
    class_map (stageBox X j d) y _ ⟨w,hw,rfl⟩,?_⟩
  · rw [push_comp,realize_unit ω E hE]
  · intro r
    exact (DFunLike.congr_fun hc r).trans (by simp [Pi.single_apply,Finsupp.single_apply,eq_comm])

lemma good_single (hE : Filtered E.hom) (r : Rect X n) (m : ℤ) :
    Good ω E (Pi.single r m) (expand ω (Pi.single r m)) := by
  rcases r with ⟨⟨⟨j,a⟩,⟨d,b⟩⟩,e⟩
  change n = j+d at e
  subst n
  let x : CellAt X j := ⟨a,fun h => h.elim⟩
  let y : CellAt X d := ⟨b,fun h => h.elim⟩
  change Good ω E (Pi.single (rect rfl x y) m) (expand ω (Pi.single (rect rfl x y) m))
  rw [expand_one]
  let u := sign ω X j d
  have hs : ((↑u⁻¹ : ℤ) * m) • (Pi.single (rect rfl x y) u.val : Rect X (j+d) → ℤ) =
      Pi.single (rect rfl x y) m := by
    funext k
    by_cases h : k = rect rfl x y
    · subst k
      rw [Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_same,smul_eq_mul,mul_comm _ m,
        mul_assoc,Units.inv_mul,mul_one]
    · rw [Pi.smul_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,zsmul_zero]
  exact hs ▸ good_smul ω E (good_unit ω E hE x y) ((↑u⁻¹ : ℤ) * m)

lemma good_all (hE : Filtered E.hom) (q : Rect X n → ℤ) :
    Good ω E q (expand ω q) := by
  letI : Fintype (Rect X n) := Fintype.ofFinite _
  have h (s : Finset (Rect X n)) :
      Good ω E (∑ r ∈ s, Pi.single r (q r)) (expand ω (∑ r ∈ s, Pi.single r (q r))) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,expand_zero]
      refine ⟨0,0,by simp,⟨0,by simp,by simp⟩,by simp⟩
    | @insert r s hr ih =>
      rw [Finset.sum_insert hr,expand_add]
      exact good_add ω E (good_single ω E hE r (q r)) ih
  have he : (∑ r, Pi.single r (q r)) = q := by
    funext r
    simp [Finset.sum_apply]
  simpa only [he] using h Finset.univ


lemma stage_inj (n k : ℕ) :
    Function.Injective (push (stageIncl X n) k) := by
  exact P202.RelativeSingularChains.inclusion_injective ℤ ℤ
    (⟨productSpace X X,@skeletonLT (X × X) _ (rectangles X) (n+1)⟩ : Pair.{u}) k

abbrev oldIncl (X : TopCat.{u}) [CWStructure X] (n : ℕ) :=
  (ProductSpec.layer X n).inclusion ≫ stageIncl X n

lemma old_inj (n k : ℕ) : Function.Injective (push (oldIncl X n) k) := by
  intro a b h
  unfold oldIncl at h
  rw [← push_comp,← push_comp] at h
  exact P202.RelativeSingularChains.inclusion_injective ℤ ℤ (ProductSpec.layer X n) k
    (stage_inj n k h)

include ω in
lemma realize_boundary (hE : Filtered E.hom) (t : TT X n)
    (b : Chains ℤ (ProductSpec.layer X n).space (n+1))
    (h : realize E n t = push (stageIncl X n) n (bd _ n b)) : t = 0 := by
  let q := unpack ω t
  have e : expand ω q = t := expand_unpack ω t
  have hg := good_all ω E hE q
  rw [e] at hg
  obtain ⟨y,r,hy,hr,hq⟩ := hg
  have hz := boundary_class _ _ _ hr b (stage_inj _ _ (hy.trans h))
  have eq : q = 0 := by
    funext a
    rw [← hq,hz,map_zero]; rfl
  rw [← e,eq,expand_zero]

lemma d_sq {Y : TopCat.{u}} (x : Chains ℤ Y (n+1+1)) :
    bd Y n (bd Y (n+1) x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((complex ℤ ℤ Y).d_comp_d (n+2) (n+1) n)) x

lemma realize_d (t : TT X (n+1)) :
    bd (productSpace X X) n (realize E (n+1) t) =
      realize E n (((cellTotal X).d (n+1) n).hom t) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((toProduct E).comm (n+1) n)) t


-- The lower chain represents a boundary after differentiation.  The
-- realization in that degree detects zero by its relative coordinates.
include ω in
lemma close (hE : Filtered E.hom) (z : Chains ℤ (productSpace X X) n)
    (hz : ∀ i, ((complex ℤ ℤ (productSpace X X)).d n i).hom z = 0)
    (t : TT X n) (a : Chains ℤ (ProductSpec.layer X n).sub n)
    (b : Chains ℤ (productSpace X X) (n+1))
    (h : z - realize E n t - bd _ n b = push (oldIncl X n) n a) :
    (∀ i, ((cellTotal X).d n i).hom t = 0) ∧
      (∀ i, ((complex ℤ ℤ (ProductSpec.layer X n).sub).d n i).hom a = 0) := by
  suffices ∀ i, ((cellTotal X).d n i).hom t = 0 ∧
      ((complex ℤ ℤ (ProductSpec.layer X n).sub).d n i).hom a = 0 from
    ⟨fun i => (this i).1,fun i => (this i).2⟩
  intro i
  by_cases hi : i+1 = n
  · subst n
    have hd := congrArg (bd (productSpace X X) i) h
    have hz' : bd (productSpace X X) i z = 0 := hz i
    rw [map_sub,map_sub,hz',zero_sub,d_sq,sub_zero,realize_d] at hd
    have hp : -realize E i (((cellTotal X).d (i+1) i).hom t) =
        push (oldIncl X (i+1)) i (bd _ i a) := hd.trans (push_d _ _)
    letI := Product.structureOnProduct X
    let l := (lowerIso (X × X) (i+1)).hom
    have hh : ((cellTotal X).d (i+1) i).hom t = 0 := by
      apply realize_boundary ω E hE _ (- push l (i+1) a)
      rw [map_neg,map_neg,← neg_eq_iff_eq_neg]
      refine hp.trans ?_
      have hl : bd _ i (push l (i+1) a) = push l i (bd _ i a) := push_d l a
      erw [hl,push_comp]
      rfl
    refine ⟨hh,?_⟩
    rw [hh,map_zero,neg_zero] at hp
    apply old_inj (X := X) (i+1) i
    rw [map_zero]
    exact hp.symm
  · rw [(cellTotal X).shape n i (by simp [hi]),
        (complex ℤ ℤ (ProductSpec.layer X n).sub).shape n i (by simp [hi])]
    exact ⟨rfl,rfl⟩

include ω in
lemma closed_and_bounds (hE : Filtered E.hom) (z : Chains ℤ (productSpace X X) n)
    (hz : ∀ i, ((complex ℤ ℤ (productSpace X X)).d n i).hom z = 0)
    (t : TT X n) (a : Chains ℤ (ProductSpec.layer X n).sub n)
    (b : Chains ℤ (productSpace X X) (n+1))
    (h : z - realize E n t - bd _ n b = push (oldIncl X n) n a) :
    (∀ i, ((cellTotal X).d n i).hom t = 0) ∧
      ∃ u, z - realize E n t = bd _ n u := by
  obtain ⟨ht,ha⟩ := close ω E hE z hz t a b h
  letI := Product.structureOnProduct X
  have hv := ((P202Specs.SingularChains.homologyFunctor ℤ ℤ (n : ℤ)).mapIso
    (lowerIso (X × X) n)).isZero_iff.mpr (skeletalVanishing (X × X) ℤ ℤ n n le_rfl)
  obtain ⟨v,hv'⟩ := fill hv a ha
  refine ⟨ht,push (oldIncl X n) (n+1) v + b,?_⟩
  rw [map_add,← sub_eq_iff_eq_add,h]
  exact (congrArg (push (oldIncl X n) n) hv'.symm).trans (push_d _ _).symm


lemma class_difference {P : Pair.{u}} {x y : Chains ℤ P.space n}
    {r : relativeHomology ℤ ℤ P (n : ℤ)} (hx : HasClass P n x r) (hy : HasClass P n y r) :
    HasClass P n (x-y) 0 := by
  obtain ⟨w,hw,hr⟩ := hx
  obtain ⟨v,hv,hs⟩ := hy
  refine ⟨w-v,?_,?_⟩
  · rw [map_sub,hw,hv,map_sub]
  · rw [map_sub,hr,hs,sub_self]

def weighted (d₁ d₂ : C(sk X n,X)) (c : PDSpec.cycles (X := sk X n) ∅ n) : TT X n :=
  expand ω (fun a => coords ω (imageClass d₁ d₂ c) a)


lemma original (d₁ d₂ : C(sk X n,X)) (hd : productSkeleton d₁ d₂ n)
    (c : PDSpec.cycles (X := sk X n) ∅ n) :
    ∃ x, HasClass (ProductSpec.layer X n) n x (imageClass d₁ d₂ c) ∧
      push (stageIncl X n) n x = push (Y := productSpace X X) (TopCat.ofHom (d₂.prodMk d₁)) n c.val := by
  obtain ⟨f,z,hf,hz,himg⟩ := productImage d₁ d₂ hd c
  refine ⟨push (TopCat.ofHom f) n c.val,?_,?_⟩
  · rw [himg]
    have h := lift_image (ProductSpec.layer X n) (TopCat.ofHom f) z
    unfold ProductSpec.Represents at hz
    rw [hz] at h
    exact h
  · have eq : TopCat.ofHom f ≫ stageIncl X n = TopCat.ofHom (d₂.prodMk d₁) := by
      apply TopCat.ext
      exact hf
    rw [push_comp,eq]

lemma same_layer (hE : Filtered E.hom) (x : Chains ℤ (ProductSpec.layer X n).space n)
    (r : Rel X n) (hx : HasClass (ProductSpec.layer X n) n x r) :
    ∃ (y : Chains ℤ (ProductSpec.layer X n).space n)
      (b : Chains ℤ (ProductSpec.layer X n).space (n+1))
      (a : Chains ℤ (ProductSpec.layer X n).sub n),
      push (stageIncl X n) n y = realize E n (expand ω (fun i => coords ω r i)) ∧
      x - y - bd _ n b = push (ProductSpec.layer X n).inclusion n a := by
  obtain ⟨y,s,hy,hs,hq⟩ := good_all ω E hE (fun i => coords ω r i)
  have er : s = r := by
    obtain ⟨B,_,he⟩ := (productDiskCoordinates (X := X) n ω).1
    have h : coords ω s = coords ω r := Finsupp.ext hq
    rw [he] at h
    exact B.injective h
  subst s
  obtain ⟨b,a,hba⟩ := zero_class _ _ (class_difference hx hs)
  exact ⟨y,b,a,hy,hba⟩

lemma push_difference (x y : Chains ℤ (ProductSpec.layer X n).space n)
    (b : Chains ℤ (ProductSpec.layer X n).space (n+1))
    (a : Chains ℤ (ProductSpec.layer X n).sub n)
    (h : x - y - bd _ n b = push (ProductSpec.layer X n).inclusion n a) :
    push (stageIncl X n) n x - push (stageIncl X n) n y -
      bd _ n (push (stageIncl X n) (n+1) b) = push (oldIncl X n) n a := by
  rw [show bd _ n (push (stageIncl X n) (n+1) b) = push (stageIncl X n) n (bd _ n b) from push_d _ _,
    ← map_sub,← map_sub,h,push_comp]

/-- Lift the whole cycle once. No restriction of the product map to
a smaller source skeleton enters this comparison. -/
lemma assemble (hE : Filtered E.hom) (d₁ d₂ : C(sk X n,X)) (hd : productSkeleton d₁ d₂ n)
    (c : PDSpec.cycles (X := sk X n) ∅ n) :
    (∀ i, ((cellTotal X).d n i).hom (weighted ω d₁ d₂ c) = 0) ∧
    ∃ u, push (Y := productSpace X X) (TopCat.ofHom (d₂.prodMk d₁)) n c.val - realize E n (weighted ω d₁ d₂ c) =
      bd _ n u := by
  obtain ⟨x,hx,hf⟩ := original d₁ d₂ hd c
  obtain ⟨y,b,a,hy,hba⟩ := same_layer ω E hE x _ hx
  have hp := push_difference x y b a hba
  rw [hf,hy] at hp
  have hz := (CollapseOrientation.memCycle _).mp
    (capPush_cycle (Y := productSpace X X) (d₂.prodMk d₁) c)
  exact closed_and_bounds ω E hE _ hz (weighted ω d₁ d₂ c) a _ hp

lemma slot (e : j+d=n) (d₁ d₂ : C(sk X n,X)) (c : PDSpec.cycles (X := sk X n) ∅ n) :
    ((sign ω X j d : ℤ) • weighted ω d₁ d₂ c) ⟨(j,d),e⟩ = matrixTensor ω e d₁ d₂ c := by
  letI := cellList X j
  letI := cellList X d
  rw [Pi.smul_apply]
  change (sign ω X j d : ℤ) • ((↑(sign ω X j d)⁻¹ : ℤ) •
    ∑ a : CellAt X j, ∑ b : CellAt X d, productDegrees ω e d₁ d₂ c a b •
      basis ω X j d (a,b)) = _
  rw [← mul_zsmul,Units.mul_inv,one_zsmul]
  simp only [basis_eq,matrixTensor]

theorem compare : tensorComparison.{u} := by
  intro X _ _ j d n ω e
  refine ⟨sign ω X j d,?_⟩
  intro E hE d₁ d₂ hd c
  obtain ⟨ht,u,hu⟩ := assemble ω E hE d₁ d₂ hd c
  let k : ℤ := sign ω X j d
  rw [← slot ω e d₁ d₂ c]
  refine tensor_of_total E e _ _ ?_ _ (k • u) ?_
  · intro i
    rw [map_zsmul,ht,zsmul_zero]
  · change k • push (Y := productSpace X X) (TopCat.ofHom (d₂.prodMk d₁)) n c.val -
      realize E n (k • weighted ω d₁ d₂ c) = bd _ n (k • u)
    rw [map_zsmul,← smul_sub,hu,map_zsmul]

end Assembly

theorem productCells : ProductSpec.formulaType.{u} :=
  productCells_of_tensorComparison Assembly.compare

lemma shuffle_degree (E : HomotopyEquiv (CCell (emptyPair X)) (Sing (emptyPair X)))
    (hE : Filtered E.hom) (ω : ∀ k, DiskOrientation.{u} k) (j d : ℕ) :
    ∃ ε : ℤˣ, ∀ (a : CellAt X j) (b : CellAt X d),
      ∃ w : (nonnegative ℤ ℤ (boxStage X j d)).cycles (j+d),
      (nonnegative ℤ ℤ (boxStage X j d)).iCycles (j+d) w =
        (projection (chainFunctor ℤ ℤ) (boxStage X j d)).f (j+d)
          (P202.ShuffleChains.shuffleComponent ℤ (stageX X j).space (stageX X d).space j d
            (diskRepresentative E hE ω j a ⊗ₜ[ℤ] diskRepresentative E hE ω d b)) ∧
      coords ω ((relativeHomologyFunctor ℤ ℤ ((j+d : ℕ) : ℤ)).map (stageBox X j d)
        ((homologyIso ℤ (boxStage X j d) (j+d)).inv
          ((nonnegative ℤ ℤ (boxStage X j d)).homologyπ (j+d) w))) =
        Finsupp.single (rect rfl a b) (ε : ℤ) :=
  ⟨Assembly.sign ω X j d, Assembly.shuffle_fixed E hE ω j d⟩

end IndexGeometry.TOP08.CollapseCap
