import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LocalCoefficients
noncomputable section
namespace IndexGeometry.TOP08.LocalCoefficients
open LocalSpec P202Specs.Topology JointTopology.Homotopy.HCover.Spec
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {X : Type u} [TopologicalSpace X] (b : X)

theorem loopSingle (p : PathClass b b) (k : ℤ) :
    loopCoords b (Finsupp.single p k) = MonoidAlgebra.single (ofClass p) k := by
  unfold loopCoords
  rw [AddEquiv.trans_apply]
  change MonoidAlgebra.coeffAddEquiv.symm (Finsupp.equivMapDomain _ (Finsupp.single p k)) = _
  rw [Finsupp.equivMapDomain_single]
  rfl

theorem regularAction : LocalSpec.regularAction.{u} := by
  intro X _ b g a
  change PathClass b b →₀ ℤ at a
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a d ha hd => simp only [map_add, ha, hd, add_mul]
  | single p k =>
    change loopCoords b (Finsupp.equivMapDomain (appendPath b (pathClass g)) (Finsupp.single p k)) = _
    rw [Finsupp.equivMapDomain_single, loopSingle, loopSingle, unitG,
      MonoidAlgebra.single_mul_single, mul_one]
    rfl

variable (C : Type w) [AddCommGroup C] [Module (groupRing b) C]
def contract : ((regular b).F b ⊗[ℤ] C) →ₗ[ℤ] C :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun a c => loopCoords b a • c)
    (by intros; rw [map_add, add_smul])
    (by intros; rw [map_zsmul, smul_assoc])
    (by intros; rw [smul_add])
    (by intros; rw [smul_comm]))

theorem contract_rel : relations b (regular b) C ≤ LinearMap.ker (contract b C) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,a,c,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
  change loopCoords b ((regular b).transport (pathClass g) a) • c - loopCoords b a • (unitG b g • c) = 0
  rw [regularAction b g a, mul_smul, sub_self]

def baseGenerator : (regular b).F b := (loopCoords b).symm 1

theorem generator (p : PathClass b b) :
    (regular b).transport p (baseGenerator b) = Finsupp.single p 1 := by
  apply (loopCoords b).injective
  change loopCoords b ((regular b).transport (pathClass (ofClass p)) _) = _
  rw [regularAction b, baseGenerator, AddEquiv.apply_symm_apply, one_mul, loopSingle]

theorem regularTensor : LocalSpec.regularTensor.{u,w} := by
  intro X _ b C _ _
  let S := relations b (regular b) C
  let f := S.liftQ (contract b C) (contract_rel b C)
  let j := S.mkQ.comp (TensorProduct.mk ℤ _ C (baseGenerator b))
  have hf (a : (regular b).F b) (c : C) :
      f (S.mkQ (a ⊗ₜ[ℤ] c)) = loopCoords b a • c := rfl
  have hj (c : C) : f (j c) = c := by
    change f (S.mkQ (baseGenerator b ⊗ₜ[ℤ] c)) = c
    rw [hf, baseGenerator, AddEquiv.apply_symm_apply, one_smul]
  have h (a : PathClass b b →₀ ℤ) (c : C) :
      j (f (S.mkQ (a ⊗ₜ[ℤ] c))) = S.mkQ (a ⊗ₜ[ℤ] c) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | single p k =>
      have h1 : j (f (S.mkQ (Finsupp.single p 1 ⊗ₜ[ℤ] c))) =
          S.mkQ (Finsupp.single p 1 ⊗ₜ[ℤ] c) := by
        rw [hf, loopSingle]
        symm
        apply (Submodule.Quotient.eq S).mpr
        apply Submodule.subset_span
        exact ⟨ofClass p,baseGenerator b,c,by rw [show pathClass (ofClass p) = p from rfl, generator]; rfl⟩
      rw [← Finsupp.smul_single_one p k, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, h1]
  have hi : Function.LeftInverse j f := by
    intro z
    refine Submodule.Quotient.induction_on S z ?_
    intro t
    change j (f (S.mkQ t)) = S.mkQ t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a c => exact h a c
  exact ⟨LinearEquiv.ofLinearMap f j (LinearMap.ext hj) (LinearMap.ext hi),hf⟩

theorem tensorMap : LocalSpec.tensorMap.{u,v,w} := by
  intro X _ b L C D _ _ _ _ d
  let S := relations b L C
  let T := relations b L D
  let m := TensorProduct.map (LinearMap.id (R := ℤ) (M := L.F b)) d.toAddMonoidHom.toIntLinearMap
  have h : S ≤ LinearMap.ker (T.mkQ.comp m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,a,c,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    change T.mkQ (L.transport (pathClass g) a ⊗ₜ[ℤ] d c) = T.mkQ (a ⊗ₜ[ℤ] d (unitG b g • c))
    rw [map_smul]
    exact (Submodule.Quotient.eq T).mpr (Submodule.subset_span ⟨g,a,d c,rfl⟩)
  refine ⟨S.liftQ _ h, fun _ _ => rfl, ?_⟩
  intro f hf
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on S z ?_
  intro t
  change f (S.mkQ t) = (S.liftQ _ h) (S.mkQ t)
  induction t using TensorProduct.inductionOn with
  | tmul a c => exact hf a c
  | add x y hx hy => simp only [map_add, hx, hy]

theorem regularNatural : LocalSpec.regularNatural.{u,w} := by
  intro X _ b C D _ _ _ _ d f i j hf hi hj z
  let S := relations b (regular b) C
  refine Submodule.Quotient.induction_on S z ?_
  intro t
  change j (f (S.mkQ t)) = d (i (S.mkQ t))
  induction t using TensorProduct.inductionOn with
  | tmul a c =>
    change j (f (pureTensor b (regular b) C a c)) = d (i (pureTensor b (regular b) C a c))
    rw [hf,hi,hj,map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem cochainHom : LocalSpec.cochainHom.{u,v,w} := by
  intro X _ b L C _ _
  let := fibreModule b L
  have single (g : Pi1 X b) (k : ℤ) (a : L.F b) :
      (MonoidAlgebra.single g k : groupRing b) • a =
        k • L.transport (pathClass g⁻¹) a := by
    change action b L (MonoidAlgebra.single g k) a = _
    unfold action
    rw [MonoidAlgebra.lift_single]
    rfl
  have cancel (g : Pi1 X b) (a : L.F b) :
      L.transport (pathClass g) (L.transport (pathClass g⁻¹) a) = a := by
    rw [← L.comp]
    change L.transport (pathClass (g⁻¹*g)) a = a
    rw [inv_mul_cancel]
    exact L.refl _ _
  have lin (f : equivariant b L C) (r : groupRing b) (c : C) :
      f.val (r • c) = r • f.val c := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_smul, map_add, hx, hy, add_smul]
    | single g k =>
      have h : f.val (unitG b g • c) = L.transport (pathClass g⁻¹) (f.val c) :=
        (L.transport (pathClass g)).injective ((f.property g c).trans (cancel g _).symm)
      have hk : MonoidAlgebra.single g k = k • unitG b g := by
        simp [unitG, MonoidAlgebra.smul_single]
      rw [single, hk, smul_assoc, map_zsmul, h]
  let forward (f : equivariant b L C) : C →ₗ[groupRing b] L.F b :=
    { f.val with map_smul' := lin f }
  let back (f : C →ₗ[groupRing b] L.F b) : equivariant b L C :=
    ⟨f.toAddMonoidHom, by
      intro g c
      change L.transport (pathClass g) (f (unitG b g • c)) = f c
      rw [map_smul,unitG,single,one_smul,cancel]⟩
  exact ⟨⟨⟨forward,back,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩, fun _ _ => rfl⟩

open DeckSpec
theorem regularRelative : LocalSpec.regularRelative.{u,v} := by
  intro X _ _ Y _ f b hp A
  obtain ⟨cw,B,a,i,d,hB,ha,hcomp,_,_,coords⟩ := DeckChains.based f b hp A
  let l := fun n c => Classical.choice ((DeckChains.coordinates f b hp A n).1 c)
  obtain ⟨r,δ,_,hr,hδ,hsq⟩ := coords l (fun _ _ => 1)
  choose j hj using fun n => regularTensor b (FreeDeck b A n)
  choose D hD using fun n => (tensorMap b (regular b) (δ n)).exists
  have nat (n) := regularNatural b (δ n) (D n) (j (n+1)) (j n) (hD n) (hj (n+1)) (hj n)
  refine ⟨cw,B,a,r,δ,D,(fun n => (j n).toAddEquiv.trans (r n).symm),
    hB,ha,hcomp,hr,hδ,hD,?_,?_,?_⟩
  · intro n t c
    rw [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    exact hj n t c
  · intro n z
    apply (r n).injective
    rw [← hδ, AddEquiv.trans_apply, AddEquiv.trans_apply,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact nat n z
  · intro n z
    apply (j n).injective
    rw [nat,nat,hsq,map_zero]


open scoped Classical DirectSum

theorem cochainFibres : LocalSpec.cochainFibres.{u,v,w} := by
  intro X _ b L I x p
  let := fibreModule b L
  obtain ⟨e,he⟩ := cochainHom b L (I →₀ groupRing b)
  let t := Finsupp.lift (L.F b) (groupRing b) I
  let j : (I → L.F b) ≃+ (∀ i, L.F (x i)) :=
    AddEquiv.piCongrRight (fun i => L.transport (p i))
  refine ⟨(e.trans t.symm).trans j, ?_⟩
  intro f i g
  change _ = L.transport (p i) (e f (Finsupp.single i 1))
  rw [he,L.comp]
  congr 1
  have h := f.property g (Finsupp.single i 1)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h
  exact h

section
variable {I : Type w} {M : Type*} [AddCommGroup M]

def extendDeck (F : I → Pi1 X b → M) : (I →₀ groupRing b) →ₗ[ℤ] M :=
  Finsupp.lsum ℤ fun i =>
    ((Finsupp.lift M ℤ (Pi1 X b)) (F i)).comp
      (MonoidAlgebra.coeffAddEquiv.toAddMonoidHom.toIntLinearMap)

theorem extendDeck_single (F : I → Pi1 X b → M) (i : I) (g : Pi1 X b) :
    extendDeck b F (Finsupp.single i (unitG b g)) = F i g := by
  rw [extendDeck,Finsupp.lsum_single]
  change Finsupp.lift M ℤ (Pi1 X b) (F i) (Finsupp.single g 1) = _
  simp

theorem freeInduction {P : (I →₀ groupRing b) → Prop}
    (z : P 0) (add : ∀ a c, P a → P c → P (a+c))
    (smul : ∀ (k : ℤ) a, P a → P (k • a))
    (gen : ∀ i g, P (Finsupp.single i (unitG b g))) (c) : P c := by
  induction c using Finsupp.induction_linear with
  | zero => exact z
  | add x y hx hy => exact add _ _ hx hy
  | single i r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => simpa using z
    | add x y hx hy => rw [Finsupp.single_add]; exact add _ _ hx hy
    | single g k =>
      have h := smul k _ (gen i g)
      rw [Finsupp.smul_single,unitG,MonoidAlgebra.smul_single,smul_eq_mul,mul_one] at h
      exact h

theorem unitG_mul (g h : Pi1 X b) : unitG b g * unitG b h = unitG b (g*h) := by
  simp [unitG,MonoidAlgebra.single_mul_single]

theorem translated (g h : Pi1 X b) (i : I) :
    unitG b g • Finsupp.single i (unitG b h) = Finsupp.single i (unitG b (g*h)) := by
  rw [Finsupp.smul_single,smul_eq_mul,unitG_mul]
end

section
variable (L : System.{u,v} X) {U : Type*} [AddCommGroup U] [Module (groupRing b) U]
  {V : Type*} [AddCommGroup V]

theorem descend (m : L.F b →ₗ[ℤ] U →ₗ[ℤ] V)
    (h : ∀ g a c, m (L.transport (pathClass g) a) c = m a (unitG b g • c)) :
    ∃ f : Balanced b L U →ₗ[ℤ] V, ∀ a c, f (pureTensor b L U a c) = m a c := by
  have hk : relations b L U ≤ LinearMap.ker (TensorProduct.lift m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,a,c,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, h, sub_self]
  exact ⟨(relations b L U).liftQ _ hk, fun _ _ => rfl⟩

theorem pure_balance (g : Pi1 X b) (a : L.F b) (c : U) :
    pureTensor b L U (L.transport (pathClass g) a) c = pureTensor b L U a (unitG b g • c) :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨g,a,c,rfl⟩)

theorem balancedInduction {P : Balanced b L U → Prop}
    (pure : ∀ a c, P (pureTensor b L U a c))
    (add : ∀ x y, P x → P y → P (x+y)) (z) : P z := by
  let S := relations b L U
  refine Submodule.Quotient.induction_on S z ?_
  intro t
  change P (S.mkQ t)
  induction t using TensorProduct.inductionOn with
  | tmul a c => exact pure a c
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
end

theorem chainFibres : LocalSpec.chainFibres.{u,v,w} := by
  intro X _ b L I x p
  let U := I →₀ groupRing b
  let V := FibreChains L x
  let φ : U →ₗ[ℤ] L.F b →ₗ[ℤ] V := extendDeck b fun i g =>
    (insertCoeff L x i).comp
      (L.transport ((pathClass g).trans (p i))).toAddMonoidHom.toIntLinearMap
  have key (i) (g) (a) : φ (Finsupp.single i (unitG b g)) a =
      insertCoeff L x i (L.transport ((pathClass g).trans (p i)) a) := by
    unfold φ
    rw [extendDeck_single]
    rfl
  have bal (g : Pi1 X b) (a : L.F b) (c : U) :
      φ.flip (L.transport (pathClass g) a) c = φ.flip a (unitG b g • c) := by
    induction c using freeInduction b with
    | z => simp
    | add x y hx hy => rw [map_add,smul_add,map_add,hx,hy]
    | smul k c h => rw [map_smul,smul_comm (unitG b g),map_smul,h]
    | gen i h =>
      rw [translated,LinearMap.flip_apply,LinearMap.flip_apply,key,key,← L.comp]
      change _ = insertCoeff L x i (L.transport (((pathClass g).trans (pathClass h)).trans (p i)) a)
      rw [Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨e,he⟩ := descend b L φ.flip bal
  have compute (i) (g) (a) : e (pureTensor b L U a (Finsupp.single i (unitG b g))) =
      insertCoeff L x i (L.transport ((pathClass g).trans (p i)) a) :=
    (he _ _).trans (key i g a)
  let ψ : ∀ i, L.F (x i) →ₗ[ℤ] Balanced b L U := fun i =>
    ((relations b L U).mkQ.comp ((TensorProduct.mk ℤ (L.F b) U).flip
      (Finsupp.single i 1))).comp (L.transport (p i)).symm.toAddMonoidHom.toIntLinearMap
  let j : V →ₗ[ℤ] Balanced b L U := DirectSum.toModule ℤ I _ ψ
  have back (i) (a) : j (insertCoeff L x i a) =
      pureTensor b L U ((L.transport (p i)).symm a) (Finsupp.single i 1) := by
    unfold j insertCoeff
    rw [DirectSum.toModule_lof]
    rfl
  have hj (z : V) : e (j z) = z := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | of i a =>
      change e (j (insertCoeff L x i a)) = insertCoeff L x i a
      rw [back,show (1 : groupRing b) = unitG b 1 from rfl,compute]
      change insertCoeff L x i (L.transport ((Path.Homotopic.Quotient.refl b).trans (p i)) _) = _
      rw [Path.Homotopic.Quotient.refl_trans,AddEquiv.apply_symm_apply]
  have hi (z : Balanced b L U) : j (e z) = z := by
    induction z using balancedInduction b L with
    | add x y hx hy => simp only [map_add,hx,hy]
    | pure a c =>
      induction c using freeInduction b with
      | z => simp [pureTensor]
      | add x y hx hy => simp only [pureTensor,TensorProduct.tmul_add,map_add] at *; rw [hx,hy]
      | smul k c h =>
        unfold pureTensor
        rw [TensorProduct.tmul_smul,map_smul,map_smul,map_smul,h]
      | gen i g =>
        rw [compute,back,L.comp,AddEquiv.symm_apply_apply,pure_balance,
          Finsupp.smul_single,smul_eq_mul,mul_one]
  exact ⟨LinearEquiv.ofLinearMap e j (LinearMap.ext hj) (LinearMap.ext hi),compute⟩

open SubgroupCover

theorem pathAt {x : X} (q : Total b) (h : x = endpoint ⊥ q) :
    ∃ p : PathClass b x, mkClass ⊥ p = q := by
  subst x
  rcases q with ⟨y,q⟩
  exact ⟨q.out, congrArg (fun z => (⟨y,z⟩ : Total b)) (Quotient.out_eq q)⟩

def precompose (L : System.{u,v} X) {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module (groupRing b) U] [Module (groupRing b) V] (δ : U →ₗ[groupRing b] V) :
    equivariant b L V →+ equivariant b L U where
  toFun h := ⟨h.val.comp δ.toAddMonoidHom, by
    intro g c
    change L.transport (pathClass g) (h.val (δ (unitG b g • c))) = h.val (δ c)
    rw [map_smul]
    exact h.property g (δ c)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cellularComparison : LocalSpec.cellularComparison.{u,v,w} := by
  intro Z _ _ X _ f b hp A L l ε
  obtain ⟨cw,B,a,i,d,hB,ha,hcomp,hi,hd,coords⟩ := DeckChains.based f b hp A
  obtain ⟨r,δ,hr,heq,hδ,hsq⟩ := coords l ε
  have paths (n) (c : RelCell A n) :
      ∃ p : PathClass b (site f A n c), mkClass ⊥ p = ((l n c).val (centre n)).val.2 := by
    apply pathAt
    exact (congrArg f ((l n c).property (centre n))).symm.trans
      ((l n c).val (centre n)).property
  choose p hp' using paths
  choose e he using fun n => chainFibres b L (site f A n) (p n)
  choose j hj using fun n => cochainFibres b L (site f A n) (p n)
  choose T hT using fun n => (tensorMap b L (δ n)).exists
  let D := fun n => (e n).toLinearMap.comp ((T n).comp (e (n+1)).symm.toLinearMap)
  let E := fun n => (j (n+1)).toAddMonoidHom.comp
    ((precompose b L (δ n)).comp (j n).symm.toAddMonoidHom)
  have Dc (n) (z) : D n (e (n+1) z) = e n (T n z) := by
    change e n (T n ((e (n+1)).symm (e (n+1) z))) = _
    rw [LinearEquiv.symm_apply_apply]
  have Ec (n) (h) : E n (j n h) = j (n+1) (precompose b L (δ n) h) := by
    change j (n+1) (precompose b L (δ n) ((j n).symm (j n h))) = _
    rw [AddEquiv.symm_apply_apply]
  refine ⟨cw,B,a,i,d,r,δ,p,e,j,D,E,hB,ha,hcomp,hi,hd,hr,heq,hδ,hp',he,hj,?_,?_,?_,?_⟩
  · intro n t z
    rw [Dc,hT]
  · intro n h z
    rw [Ec,AddEquiv.symm_apply_apply]
    rfl
  · intro n z
    obtain ⟨y,rfl⟩ := (e (n+2)).surjective z
    rw [Dc,Dc]
    induction y using balancedInduction b L with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,zero_add]
    | pure a c => rw [hT,hT,hsq]; simp [pureTensor]
  · intro n h
    obtain ⟨k,rfl⟩ := (j n).surjective h
    rw [Ec,Ec]
    suffices eq : precompose b L (δ (n+1)) (precompose b L (δ n) k) = 0 by
      rw [eq]; exact (j (n+2)).map_zero
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    change k.val (δ n (δ (n+1) z)) = 0
    rw [hsq,map_zero]

universe s r
section
variable {A : System.{u,v} X} {B : System.{u,s} X} {K : System.{u,r} X}
  {U V W : Type w} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module (groupRing b) U] [Module (groupRing b) V] [Module (groupRing b) W]

theorem front_tmul (m : Pairing A B K) (h : equivariant b A V) (a : B.F b)
    (x : V) (y : W) :
    frontValue b m h a (x ⊗ₜ[ℤ] y) = pureTensor b K W (m.pair b (h.val x) a) y := rfl

theorem front_balance (m : Pairing A B K) (h : equivariant b A V)
    (g : Pi1 X b) (a : B.F b) (z : V ⊗[ℤ] W) :
    frontValue b m h (B.transport (pathClass g) a) z =
      frontValue b m h a (TensorProduct.map (deckMove b V g) (deckMove b W g) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [TensorProduct.map_tmul,front_tmul,front_tmul]
    change _ = pureTensor b K W (m.pair b (h.val (unitG b g • x)) a) (unitG b g • y)
    rw [← pure_balance,m.natural,h.property g x]

theorem balanced_ext {P : Type*} [AddCommGroup P]
    {f g : Balanced b B U →ₗ[ℤ] P}
    (h : ∀ a c, f (pureTensor b B U a c) = g (pureTensor b B U a c)) : f = g := by
  apply LinearMap.ext
  intro z
  induction z using balancedInduction b B with
  | pure a c => exact h a c
  | add x y hx hy => rw [map_add,map_add,hx,hy]
end

theorem capDescent : LocalSpec.capDescent.{u,v,w,s,r} := by
  intro X _ b A B K U V W _ _ _ _ _ _ m Δ hd
  have existsCap (h : equivariant b A V) :
      ∃ f : Balanced b B U →ₗ[ℤ] Balanced b K W, IsFrontCap b m Δ h f := by
    have hadd (a a' : B.F b) : (frontValue b m h (a+a')).comp Δ =
        (frontValue b m h a).comp Δ + (frontValue b m h a').comp Δ := by
      apply LinearMap.ext
      intro c
      simp only [LinearMap.comp_apply,LinearMap.add_apply]
      induction Δ c using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy,add_add_add_comm]
      | tmul x y =>
        rw [front_tmul,front_tmul,front_tmul,map_add]
        simp only [pureTensor,TensorProduct.add_tmul,map_add]
    let F := (AddMonoidHom.mk' (fun a => (frontValue b m h a).comp Δ) hadd).toIntLinearMap
    apply descend b B F
    intro g a c
    change frontValue b m h _ (Δ c) = frontValue b m h a (Δ (unitG b g • c))
    rw [hd,front_balance]
  choose f hf using existsCap
  have add (h k) : f (h+k) = f h + f k := by
    apply balanced_ext b
    intro a c
    rw [LinearMap.add_apply,hf (h+k),hf h,hf k]
    induction Δ c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy,add_add_add_comm]
    | tmul x y =>
      rw [front_tmul,front_tmul,front_tmul]
      change pureTensor b K W (m.pair b (h.val x + k.val x) a) y = _
      simp only [map_add,LinearMap.add_apply,pureTensor,TensorProduct.add_tmul]
  refine ⟨(AddMonoidHom.mk' f add).toIntLinearMap,hf,?_⟩
  intro g hg
  apply LinearMap.ext
  intro h
  apply balanced_ext b
  intro a c
  exact (hg h a c).trans (hf h a c).symm

theorem capNaturality : LocalSpec.capNaturality.{u,v,w,s,r} := by
  intro X _ b A B K U V W U' V' W' _ _ _ _ _ _ _ _ _ _ _ _ m Δ Δ' f g k F G h h' c c'
    diag hf hg hh hc hc' z
  induction z using balancedInduction b B with
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure a x =>
    rw [hf,hc,hc',diag]
    induction Δ x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add,hu,hv]
    | tmul v w =>
      rw [TensorProduct.map_tmul,front_tmul,front_tmul,hg,hh]
      rfl

theorem capBoundary : LocalSpec.capBoundary.{u,v,w,s,r} := by
  intro X _ b A B K U V W U' V' W' _ _ _ _ _ _ _ _ _ _ _ _ m p Δ l r d g k D E h dh
    c cl cr diag hd he hh hc hl hr z
  induction z using balancedInduction b B with
  | add x y hx hy => simp only [map_add,hx,hy,smul_add,add_add_add_comm]
  | pure a x =>
    rw [hd,hc,hl,hr,diag,map_add,map_smul]
    congr 1
    · induction l x using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add,hu,hv]
      | tmul v w =>
        rw [TensorProduct.map_tmul,front_tmul,front_tmul,hh]
        rfl
    · apply congrArg (fun t => (-1 : ℤ)^p • t)
      induction r x using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add,hu,hv]
      | tmul v w =>
        rw [TensorProduct.map_tmul,front_tmul,front_tmul,he]
        rfl

theorem evaluation : LocalSpec.evaluation.{u,v,w,s} := by
  intro X _ b A B U _ _ q h hinv
  let F := (q.comp h.val.toIntLinearMap).flip
  have hb (g : Pi1 X b) (a) (c) :
      F (B.transport (pathClass g) a) c = F a (unitG b g • c) := by
    have eq := hinv g (h.val (unitG b g • c)) a
    rw [h.property] at eq
    exact eq
  obtain ⟨e,he⟩ := descend b B F hb
  refine ⟨e,he,?_⟩
  intro e' he'
  apply balanced_ext b
  intro a c
  exact (he' a c).trans (he a c).symm

theorem cupDescent : LocalSpec.cupDescent.{u,v,w,s,r} := by
  intro X _ b A B K U V W _ _ _ _ _ _ m Δ hd h k
  let f := (cupValue b m h k).comp Δ
  have equiv (g : Pi1 X b) (c : U) : K.transport (pathClass g) (f (unitG b g • c)) = f c := by
    unfold f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hd]
    induction Δ c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul v w =>
      rw [TensorProduct.map_tmul]
      change K.transport (pathClass g)
        (m.pair b (h.val (unitG b g • v)) (k.val (unitG b g • w))) =
        m.pair b (h.val v) (k.val w)
      rw [m.natural,h.property,k.property]
  exact ⟨⟨f.toAddMonoidHom,equiv⟩,fun _ => rfl,fun t ht => Subtype.ext (AddMonoidHom.ext ht)⟩

theorem capEvaluation : LocalSpec.capEvaluation.{u,v,w} := by
  intro X _ b A B C D E U V W _ _ _ _ _ _ ac ab be dc Δ h k cup cap l r compat hc hf hl hr z
  induction z using balancedInduction b C with
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure a x =>
    rw [hf,hr,hc]
    induction Δ x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv]
    | tmul v w =>
      rw [front_tmul,hl,compat]
      rfl

theorem capProduct : LocalSpec.capProduct.{u,v,w} := by
  intro X _ b A B C D E F U V W T P Q _ _ _ _ _ _ _ _ _ _ _ _
    ac ab be dc l r p q h k cup ca cb cd compat assoc hc ha hb hd z
  induction z using balancedInduction b C with
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure a x =>
    rw [ha,hd]
    let H : (V ⊗[ℤ] W) ⊗[ℤ] T →ₗ[ℤ] Balanced b F T :=
      (relations b F T).mkQ.comp (TensorProduct.map
        (((dc.pair b).flip a).comp (cupValue b ab h k)) LinearMap.id)
    have left (z : P ⊗[ℤ] T) :
        H (TensorProduct.map p LinearMap.id z) = frontValue b dc cup a z := by
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add,hu,hv]
      | tmul u v =>
        rw [TensorProduct.map_tmul,front_tmul,hc]
        rfl
    have right (z : V ⊗[ℤ] Q) :
        cb (frontValue b ac h a z) =
          H ((TensorProduct.assoc ℤ V W T).symm (TensorProduct.map LinearMap.id q z)) := by
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add,hu,hv]
      | tmul u v =>
        rw [front_tmul,hb,TensorProduct.map_tmul]
        induction q v using TensorProduct.inductionOn with
        | add y t hy ht => simp only [map_add,TensorProduct.tmul_add,hy,ht]
        | tmul y t =>
          rw [front_tmul,compat,TensorProduct.assoc_symm_tmul]
          rfl
    rw [right,assoc,LinearEquiv.symm_apply_apply,left]

end IndexGeometry.TOP08.LocalCoefficients

namespace IndexGeometry.TOP08.LocalCoefficients.Singular
attribute [local instance 2000] TensorProduct.instModule
open IndexGeometry.TOP08.LocalSpec.Singular
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
universe w
variable {Y Z : TopCat.{w}} {A B C : Set Y} {A' B' C' : Set Z} {p q n : ℕ}

theorem π_surj (Y : TopCat.{w}) (A : Set Y) (n : ℕ) :
    Function.Surjective (π Y A n) := by
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨Y,A⟩ n
  intro z
  obtain ⟨c,hc⟩ := P202.RelativeSingularChains.outsideProjection_surjective ℤ ℤ ⟨Y,A⟩ n (e z)
  exact ⟨c,e.injective ((he c).trans hc)⟩

theorem π_ker (Y : TopCat.{w}) (A : Set Y) (n : ℕ) :
    (π Y A n).ker = ((chainMap ℤ ℤ (Pair.inclusion ⟨Y,A⟩)).f n).hom.range := by
  rw [← P202.RelativeSingularChains.outsideProjection_ker]
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨Y,A⟩ n
  ext c
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← he c]
  exact ⟨fun h => by change e (π Y A n c) = 0; rw [h,map_zero],
    fun h => e.injective (h.trans e.map_zero.symm)⟩

theorem push_π (f : Y ⟶ Z) (h : Set.MapsTo f A A') (c : Chains ℤ Y n) :
    push f h n (π Y A n c) = π Z A' n (((chainMap ℤ ℤ f).f n).hom c) := by
  let k : (⟨Y,A⟩ : Pair) ⟶ (⟨Z,A'⟩ : Pair) := ⟨f,h⟩
  exact congrArg (fun g => g.f n c) (projection_map (chainFunctor ℤ ℤ) k)

theorem diff_π (c : Chains ℤ Y (n+1)) :
    diff Y A n (π Y A (n+1) c) = π Y A n (boundary ℤ ℤ Y n c) := by
  exact congrArg (fun g => g c) ((projection (chainFunctor ℤ ℤ) ⟨Y,A⟩).comm (n+1) n)

theorem π_inclusion (h : A ⊆ B) (c : Chains ℤ (Pair.sub ⟨Y,A⟩) n) :
    π Y B n (((chainMap ℤ ℤ (Pair.inclusion ⟨Y,A⟩)).f n).hom c) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [π_ker]
  let f : Pair.sub ⟨Y,A⟩ ⟶ Pair.sub ⟨Y,B⟩ :=
    TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩
  refine ⟨((chainMap ℤ ℤ f).f n).hom c,?_⟩
  exact congrArg (fun g => g.f n c)
    ((chainFunctor ℤ ℤ).map_comp f (Pair.inclusion ⟨Y,B⟩)).symm

theorem aw_natural (f : Y ⟶ Z) (e : p+q=n) (c : Chains ℤ Y n) :
    awPart Z e (((chainMap ℤ ℤ f).f n).hom c) =
    TensorProduct.map ((chainMap ℤ ℤ f).f p).hom ((chainMap ℤ ℤ f).f q).hom (awPart Y e c) :=
  congrArg (fun t => t ⟨(p,q),e⟩)
    (LinearMap.congr_fun (P202.CupProduct.chainDiagonal_natural ℤ f n).symm c)

theorem relativeDiagonal : LocalSpec.Singular.relativeDiagonal.{w} := by
  intro Y A B C h
  have part (p q n : ℕ) (e : p+q=n) :
      ∃ d : Rel Y A n →ₗ[ℤ] Rel Y B p ⊗[ℤ] Rel Y C q,
      ∀ z, d (π Y A n z) = TensorProduct.map (π Y B p) (π Y C q) (awPart Y e z) := by
    let m := (TensorProduct.map (π Y B p) (π Y C q)).comp (awPart Y e)
    have hk : (π Y A n).ker ≤ m.ker := by
      rw [π_ker]
      rintro _ ⟨z,rfl⟩
      rw [LinearMap.mem_ker]
      unfold m
      rw [LinearMap.comp_apply,aw_natural]
      induction awPart (Pair.sub ⟨Y,A⟩) e z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
      | tmul x y =>
        rw [TensorProduct.map_tmul,TensorProduct.map_tmul]
        rcases h with h|h
        · rw [π_inclusion h,TensorProduct.zero_tmul]
        · rw [π_inclusion h,TensorProduct.tmul_zero]
    exact ⟨LinearMap.liftOfSurjective (π_surj Y A n) ⟨m,hk⟩,
      fun _ => LinearMap.equivOfSurjective_apply _ hk⟩
  choose d hd using part
  refine ⟨fun {p q n} e => d p q n e,fun {_ _ _} e z => hd _ _ _ e z,?_⟩
  intro d' hd'
  funext p q n e
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := π_surj Y A n x
  exact (hd' e z).trans (hd _ _ _ e z).symm

theorem relativeNatural : LocalSpec.Singular.relativeNatural.{w} := by
  intro Y Z A B C A' B' C' f ha hb hc Δ Δ' h h' p q n e x
  obtain ⟨c,rfl⟩ := π_surj Y A n x
  rw [push_π,h',h,aw_natural]
  induction awPart Y e c using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp only [TensorProduct.map_tmul,push_π]

theorem aw_boundary (p q : ℕ) (c : Chains ℤ Y (p+q+1)) :
    awPart Y (p := p) (q := q) rfl (boundary ℤ ℤ Y (p+q) c) =
      TensorProduct.map (P202Specs.CupProduct.chainBoundary ℤ Y p) LinearMap.id
        (awPart Y (p := p+1) (q := q) (by omega) c) +
      (-1 : ℤ)^p • TensorProduct.map LinearMap.id (P202Specs.CupProduct.chainBoundary ℤ Y q)
        (awPart Y (p := p) (q := q+1) (by omega) c) :=
  congrArg (fun t => t ⟨(p,q),rfl⟩)
    (LinearMap.congr_fun (P202.CupProduct.chainDiagonal_boundary ℤ Y (p+q)).symm c)

theorem relativeBoundary : LocalSpec.Singular.relativeBoundary.{w} := by
  intro Y A B C Δ h p q x
  obtain ⟨c,rfl⟩ := π_surj Y A (p+q+1) x
  rw [diff_π,h,h,h,aw_boundary,map_add,map_zsmul]
  congr 1
  · induction awPart Y (p := p+1) (q := q) (by omega) c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp only [TensorProduct.map_tmul,LinearMap.id_apply,diff_π,P202Specs.CupProduct.chainBoundary]; rfl
  · apply congrArg (fun z => (-1 : ℤ)^p • z)
    induction awPart Y (p := p) (q := q+1) (by omega) c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp only [TensorProduct.map_tmul,LinearMap.id_apply,diff_π,P202Specs.CupProduct.chainBoundary]; rfl

end IndexGeometry.TOP08.LocalCoefficients.Singular

namespace IndexGeometry.TOP08.LocalCoefficients.Cellular
open IndexGeometry.TOP08.LocalSpec.Singular IndexGeometry.TOP08.LocalSpec.Cellular
open CategoryTheory P202.Cellular JointTopology.CellComparison
open scoped TensorProduct
attribute [local instance 2000] TensorProduct.instModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
universe u w
variable {Z : Type w} [TopologicalSpace Z] [CWStructure Z] {G : Type u} [Group G]
  {P : Subcomplex Z} {a : Action G P}

theorem forward (i : Comparison a) (g : G) (n : ℕ) (z : CellGroup P n) :
    toSing i n (leftC a g n z) =
      push (TopCat.ofHom (a.act g).map) (a.stable g) n (toSing i n z) :=
  congrArg (fun f => f z) (i.forward g n)

theorem backward (i : Comparison a) (g : G) (f : C(Z,Z))
    (h : f = (a.act g).map) (hf : Set.MapsTo f P.carrier P.carrier)
    (n : ℕ) (z : Rel (TopCat.of Z) P.carrier n) :
    fromSing i n (push (TopCat.ofHom f) hf n z) = leftC a g n (fromSing i n z) := by
  subst f
  exact congrArg (fun f => f z) (i.backward g n)

theorem forward_d (i : Comparison a) (n : ℕ) (z : CellGroup P (n+1)) :
    toSing i n (cellDiff P n z) = diff (TopCat.of Z) P.carrier n (toSing i (n+1) z) :=
  congrArg (fun f => f z) (i.e.hom.comm (n+1) n).symm

theorem backward_d (i : Comparison a) (n : ℕ) (z : Rel (TopCat.of Z) P.carrier (n+1)) :
    fromSing i n (diff (TopCat.of Z) P.carrier n z) = cellDiff P n (fromSing i (n+1) z) :=
  congrArg (fun f => f z) (i.e.inv.comm (n+1) n).symm

theorem cellularDiagonal : LocalSpec.Cellular.cellularDiagonal.{u,w} := by
  intro Z _ _ G _ P Q R a d k i j l h hd hk
  obtain ⟨Δ,hΔ,_⟩ := Singular.relativeDiagonal (TopCat.of Z) P.carrier Q.carrier R.carrier h
  refine ⟨Δ,hΔ,?_,?_⟩
  · intro p q n e g z
    have hQ : Set.MapsTo (a.act g).map Q.carrier Q.carrier := by rw [hd]; exact d.stable g
    have hR : Set.MapsTo (a.act g).map R.carrier R.carrier := by rw [hk]; exact k.stable g
    have eq := Singular.relativeNatural (TopCat.ofHom (a.act g).map)
      (a.stable g) hQ hR Δ Δ hΔ hΔ e (toSing i n z)
    simp only [transfer,LinearMap.comp_apply]
    rw [forward,eq]
    induction Δ e (toSing i n z) using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul]
      rw [backward j g _ (hd g),backward l g _ (hk g)]
  · intro p q z
    simp only [transfer,LinearMap.comp_apply]
    rw [forward_d,Singular.relativeBoundary Δ hΔ,map_add,map_zsmul]
    congr 1
    · induction Δ (p := p+1) (q := q) (by omega) (toSing i (p+q+1) z)
        using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul x y => simp only [TensorProduct.map_tmul,LinearMap.id_apply,backward_d]
    · apply congrArg (fun x => (-1 : ℤ)^p • x)
      induction Δ (p := p) (q := q+1) (by omega) (toSing i (p+q+1) z)
        using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul x y => simp only [TensorProduct.map_tmul,LinearMap.id_apply,backward_d]

end IndexGeometry.TOP08.LocalCoefficients.Cellular

namespace IndexGeometry.TOP08.LocalCoefficients.Framed
open LocalSpec LocalSpec.Framed LocalSpec.Cellular DeckSpec
open JointTopology.CellComparison P202Specs.Topology P202.Cellular
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped TensorProduct
attribute [local instance 2000] TensorProduct.instModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
universe u v s r
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Z]
  {f : C(Z,Y)} {y : Y} [CWStructure (Space f y)]
  {P : Subcomplex Z} {ω : ∀ n, DiskOrientation.{u} n} {lp : Choices f y P}

theorem coords_act (i : Frame f y P ω lp) (n) (g : Pi1 Y y) (x : CellGroup i.B n) :
    (coords i n).toLinearMap ((leftC i.action g n).hom x) =
    deckMove y _ g ((coords i n).toLinearMap x) := i.equivariant n g x

theorem coords_d (i : Frame f y P ω lp) (n) (x : CellGroup i.B (n+1)) :
    (coords i n).toLinearMap (cellDiff i.B n x) =
      integral _ _ y (i.diff n) ((coords i (n+1)).toLinearMap x) :=
  by
    simp only [cellDiff,JointTopology.CellChains.complex,ChainComplex.of_d]
    exact (i.boundary_eq n x).symm

theorem frontCap : LocalSpec.Framed.frontCap.{u,v,s,r} := by
  intro Y Z _ _ _ f y _ P Q R ω lp lq lr i j k sub
  have hs : i.B.carrier ⊆ j.B.carrier ∨ i.B.carrier ⊆ k.B.carrier := by
    rw [i.carrier,j.carrier,k.carrier]
    exact sub.imp Set.preimage_mono Set.preimage_mono
  have hl (g) : (i.action.act g).map = (j.action.act g).map :=
    ContinuousMap.ext fun x => (i.acts g x).trans (j.acts g x).symm
  have hr (g) : (i.action.act g).map = (k.action.act g).map :=
    ContinuousMap.ext fun x => (i.acts g x).trans (k.acts g x).symm
  obtain ⟨Δ,hΔ,he,hD⟩ := Cellular.cellularDiagonal i.cmp j.cmp k.cmp hs hl hr
  have act {p q n : ℕ} (e : p+q=n) : DiagonalEquivariant y (diagonal i j k Δ e) := by
    intro g c
    obtain ⟨x,rfl⟩ := (coords i n).surjective c
    have hx : unitG y g • coords i n x = coords i n (leftC i.action g n x) :=
      (i.equivariant n g x).symm
    rw [hx]
    simp only [diagonal, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rw [he]
    induction transfer i.cmp j.cmp k.cmp Δ e x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => simp only [TensorProduct.map_tmul,coords_act]
  refine ⟨Δ,hΔ,fun {_ _ _} e => act e,?_,fun {_ _ _} m {_ _ _} e => capDescent y m _ (act e)⟩
  intro p q c
  obtain ⟨x,rfl⟩ := (coords i (p+q+1)).surjective c
  have hx : i.diff (p+q) (coords i (p+q+1) x) =
      coords i (p+q) (cellDiff i.B (p+q) x) := (coords_d i _ x).symm
  rw [hx]
  simp only [diagonal,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [hD,map_add,map_zsmul]
  congr 1
  · induction transfer i.cmp j.cmp k.cmp Δ (p := p+1) (q := q) (by omega) x
      using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => simp only [TensorProduct.map_tmul,LinearMap.id_apply,coords_d]
  · apply congrArg (fun z => (-1 : ℤ)^p • z)
    induction transfer i.cmp j.cmp k.cmp Δ (p := p) (q := q+1) (by omega) x
      using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => simp only [TensorProduct.map_tmul,LinearMap.id_apply,coords_d]

end IndexGeometry.TOP08.LocalCoefficients.Framed

namespace IndexGeometry.TOP08.LocalCoefficients.Singular
open IndexGeometry.TOP08.LocalSpec.Singular
open P202Specs.SingularChains P202Specs.AlexanderWhitney
open scoped TensorProduct
attribute [local instance 2000] TensorProduct.instModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
universe w

theorem aw_single {Y : TopCat.{w}} {p q n : ℕ} (e : p+q=n) (s : Simplex Y n) :
    awPart Y e (Finsupp.single s 1) =
      Finsupp.single (interval s 0 p (by omega)) 1 ⊗ₜ[ℤ]
        Finsupp.single (interval s p q (by omega)) 1 := by
  unfold awPart
  rw [LinearMap.comp_apply,LinearMap.proj_apply,P202.CupProduct.chainDiagonal_single,one_smul]

theorem relativeCoassoc : LocalSpec.Singular.relativeCoassoc.{w} := by
  intro Y U V W T P Q l r a d hl hr ha hd p q t x
  obtain ⟨c,rfl⟩ := π_surj Y U (p+(q+t)) x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s k =>
    rw [← Finsupp.smul_single_one s k]
    unfold Represents at hl hr ha hd
    simp only [map_zsmul,LinearMap.id_apply,hl,hr,ha,hd,aw_single,TensorProduct.map_tmul,
      TensorProduct.assoc_tmul,P202.CupProduct.interval_interval, Nat.zero_add, Nat.add_zero]

end IndexGeometry.TOP08.LocalCoefficients.Singular

namespace IndexGeometry.TOP08.LocalCoefficients.Framed
open LocalSpec LocalSpec.Framed LocalSpec.Cellular DeckSpec
open JointTopology.CellComparison P202Specs.Topology P202.Cellular
open JointTopology.Homotopy.HCover.Spec KTheoryFoundations.EquivariantPrismChainsSpec
open scoped TensorProduct
attribute [local instance 2000] TensorProduct.instModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
universe u v s r
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Z]
  {f : C(Z,Y)} {y : Y} [CWStructure (Space f y)]
  {P : Subcomplex Z} {ω : ∀ n, DiskOrientation.{u} n} {lp : Choices f y P}

@[instance_reducible] def singularModule (i : Frame f y P ω lp) (n : ℕ) : Module (groupRing y) (S i n) :=
  Module.compHom (S i n) (MonoidAlgebra.lift ℤ (Module.End ℤ (S i n)) (Pi1 Y y)
    ((singularAction i.action).rep n)).toRingHom

theorem sing_act (i : Frame f y P ω lp) (n : ℕ) (g : Pi1 Y y) (x : S i n) :
    letI := singularModule i n
    unitG y g • x = (leftS i.action g).f n x := by
  change MonoidAlgebra.lift ℤ (Module.End ℤ (S i n)) (Pi1 Y y)
    ((singularAction i.action).rep n) (MonoidAlgebra.single g 1) x = _
  rw [MonoidAlgebra.lift_single,one_smul]
  rfl

attribute [local instance] singularModule

def linearize {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    [Module (groupRing y) U] [Module (groupRing y) V] [Module ℤ U] [Module ℤ V] (F : U →ₗ[ℤ] V)
    (h : ∀ g x, F (unitG y g • x) = unitG y g • F x) : U →ₗ[groupRing y] V where
  toFun := F
  map_add' := F.map_add
  map_smul' r x := by
    change F (r • x) = r • F x
    induction r using MonoidAlgebra.induction_on with
    | of g => exact h g x
    | add a b ha hb => rw [add_smul,map_add,ha,hb,add_smul]
    | smul n a ha => rw [smul_assoc,map_zsmul,ha,smul_assoc]

def upLinear (i : Frame f y P ω lp) (n : ℕ) :
    FreeDeck y P n →ₗ[groupRing y] S i n :=
  linearize (up i n) (by
    intro g x
    obtain ⟨c,rfl⟩ := (coords i n).surjective x
    have hx : unitG y g • coords i n c = coords i n (leftC i.action g n c) :=
      (i.equivariant n g c).symm
    rw [hx,sing_act]
    simp only [up,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact Cellular.forward i.cmp g n c)

def downLinear (i : Frame f y P ω lp) (n : ℕ) :
    S i n →ₗ[groupRing y] FreeDeck y P n :=
  linearize (down i n) (by
    intro g x
    rw [sing_act]
    have h := congrArg (fun f => f x) (i.cmp.backward g n)
    change fromSing i.cmp n ((leftS i.action g).f n x) =
      leftC i.action g n (fromSing i.cmp n x) at h
    simp only [down,LinearMap.comp_apply,h]
    exact i.equivariant n g _)

abbrev CanonTensor (V W : Type u) [AddCommGroup V] [AddCommGroup W] := V ⊗[ℤ] W
abbrev canonPure {V W : Type u} [AddCommGroup V] [AddCommGroup W] (v : V) (w : W) :
    CanonTensor V W := v ⊗ₜ[ℤ] w

def rebase {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [b : Module ℤ V] [c : Module ℤ W] : V ⊗[ℤ] W →+ CanonTensor V W := by
  have hb := Subsingleton.elim b (AddCommGroup.toIntModule V)
  have hc := Subsingleton.elim c (AddCommGroup.toIntModule W)
  subst b c
  exact AddMonoidHom.id _

theorem normalize_apply {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [a : Module ℤ U] [b : Module ℤ V] [c : Module ℤ W] (d : U →ₗ[ℤ] V ⊗[ℤ] W) (x : U) :
    normalize d x = rebase (d x) := by
  have ha := Subsingleton.elim a (AddCommGroup.toIntModule U)
  have hb := Subsingleton.elim b (AddCommGroup.toIntModule V)
  have hc := Subsingleton.elim c (AddCommGroup.toIntModule W)
  subst a b c
  rfl

theorem rebase_pure {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [b : Module ℤ V] [c : Module ℤ W] (v : V) (w : W) :
    rebase (v ⊗ₜ[ℤ] w) = canonPure v w := by
  have hb := Subsingleton.elim b (AddCommGroup.toIntModule V)
  have hc := Subsingleton.elim c (AddCommGroup.toIntModule W)
  subst b c
  rfl

theorem sing_move (i : Frame f y P ω lp) (g : Pi1 Y y) (a : C(Space f y,Space f y))
    (h : a = (i.action.act g).map) (ha : Set.MapsTo a i.B.carrier i.B.carrier)
    (n : ℕ) (x : S i n) :
    LocalSpec.Singular.push (TopCat.ofHom a) ha n x = unitG y g • x := by
  subst a
  exact (sing_act i n g x).symm

theorem singularComparison : LocalSpec.Framed.singularComparison.{u,v,s,r} := by
  intro Y Z _ _ _ f y _ P Q R ω lp lq lr i j k Δ hΔ
  refine ⟨singularModule i,singularModule j,singularModule k,
    sing_act i,sing_act j,sing_act k,?_⟩
  intro p q n e
  have hd : DiagonalEquivariant y (normalize (Δ e)) := by
    intro g c
    let a := (i.action.act g).map
    have hj : a = (j.action.act g).map :=
      ContinuousMap.ext fun x => (i.acts g x).trans (j.acts g x).symm
    have hk : a = (k.action.act g).map :=
      ContinuousMap.ext fun x => (i.acts g x).trans (k.acts g x).symm
    have ha : Set.MapsTo a i.B.carrier i.B.carrier := i.action.stable g
    have hb : Set.MapsTo a j.B.carrier j.B.carrier := by rw [hj]; exact j.action.stable g
    have hc : Set.MapsTo a k.B.carrier k.B.carrier := by rw [hk]; exact k.action.stable g
    have eq := Singular.relativeNatural (TopCat.ofHom a) ha hb hc Δ Δ hΔ hΔ e c
    rw [sing_move i g a rfl ha] at eq
    rw [normalize_apply,normalize_apply,eq]
    induction Δ e c using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul]
      rw [sing_move j g a hj hb,sing_move k g a hk hc,rebase_pure,rebase_pure]
      rfl
  refine ⟨hd,?_⟩
  intro A B K m
  obtain ⟨F,hF,_⟩ := tensorMap y B (upLinear i n)
  obtain ⟨G,hG,_⟩ := tensorMap y K (downLinear k q)
  let H := precompose y A (downLinear j p)
  obtain ⟨cap,hm,_⟩ := capDescent y m (normalize (Δ e)) hd
  refine ⟨F,G,H,cap,hF,hG,fun _ _ => rfl,hm,?_⟩
  intro h t c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hF,hm,normalize_apply]
  let z := up i n c
  change G (frontValue y m (H h) t
    (rebase (Δ e z))) =
    frontValue y m h t (TensorProduct.map (coords j p).toLinearMap (coords k q).toLinearMap
      (TensorProduct.map (fromSing j.cmp p) (fromSing k.cmp q) (Δ e z)))
  induction Δ e z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul,rebase_pure,canonPure,front_tmul,hG]
    rfl

end IndexGeometry.TOP08.LocalCoefficients.Framed

namespace IndexGeometry.TOP08.LocalCoefficients.Framed
open LocalSpec LocalSpec.Framed LocalSpec.Cellular DeckSpec
open JointTopology.CellComparison P202Specs.Topology P202.Cellular
open JointTopology.Homotopy.HCover.Spec KTheoryFoundations.EquivariantPrismChainsSpec
open CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
universe u v
section
variable {Y : Type u} [TopologicalSpace Y] {y : Y} {L : System.{u,v} Y}
  {U V W T : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
  [Module (groupRing y) U] [Module (groupRing y) V]
  [Module (groupRing y) W] [Module (groupRing y) T]

def induce (L : System.{u,v} Y) (f : U →ₗ[groupRing y] V) : Induced y L f where
  chains := (tensorMap y L f).exists.choose
  co := precompose y L f
  onChain := (tensorMap y L f).exists.choose_spec
  onCo _ _ := rfl

theorem inducedSquare {f : U → V} {g : W → T} {d : U → W} {e : V → T}
    (F : Induced y L f) (G : Induced y L g) (D : Induced y L d) (E : Induced y L e)
    (h : ∀ x, e (f x) = g (d x)) : Square F G D E := by
  constructor
  · intro z
    induction z using balancedInduction y L with
    | add x x' hx hx' => simp only [map_add,hx,hx']
    | pure a x => rw [F.onChain,E.onChain,D.onChain,G.onChain,h]
  · intro a
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    rw [F.onCo,E.onCo,D.onCo,G.onCo,h]

theorem inducedRetracts {f : U → V} {g : V → U} {d : U → W} {e : T → U} {h : W → U} {k : U → T}
    (F : Induced y L f) (G : Induced y L g) (D : Induced y L d) (E : Induced y L e)
    (H : Induced y L h) (K : Induced y L k)
    (eq : ∀ x, g (f x) = h (d x) + e (k x) + x) : Retracts F G D E H K := by
  constructor
  · intro z
    induction z using balancedInduction y L with
    | add x x' hx hx' => simp only [map_add,hx,hx']; abel
    | pure a x =>
      rw [F.onChain,G.onChain,D.onChain,H.onChain,K.onChain,E.onChain,eq]
      simp only [pureTensor,TensorProduct.tmul_add,map_add]
  · intro a
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change (F.co (G.co a)).val x =
      (D.co (H.co a)).val x + (K.co (E.co a)).val x + a.val x
    rw [F.onCo,G.onCo,D.onCo,H.onCo,K.onCo,E.onCo,eq,map_add,map_add]
end

attribute [local instance] singularModule
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [CWStructure Z]
  {f : C(Z,Y)} {y : Y} [CWStructure (Space f y)]
  {P : Subcomplex Z} {ω : ∀ n, DiskOrientation.{u} n} {lp : Choices f y P}

def induceCell (i : Frame f y P ω lp) (L : System.{u,v} Y) (n m : ℕ)
    (a : CellGroup i.B n ⟶ CellGroup i.B m)
    (ha : ∀ g, leftC i.action g n ≫ a = a ≫ leftC i.action g m) :
    Induced y L (inCoords i n m a.hom) :=
  induce L (linearize (y := y) (inCoords i n m a.hom) (by
    intro g x
    obtain ⟨z,rfl⟩ := (coords i n).surjective x
    have hz : unitG y g • coords i n z = coords i n (leftC i.action g n z) :=
      (i.equivariant n g z).symm
    rw [hz]
    simp only [inCoords,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    have hh : a.hom (leftC i.action g n z) = leftC i.action g m (a.hom z) :=
      congrArg (fun f => f z) (ha g)
    rw [hh]
    exact i.equivariant _ _ _))

def induceSing (i : Frame f y P ω lp) (L : System.{u,v} Y) (n m : ℕ)
    (a : S i n ⟶ S i m)
    (ha : ∀ g, (leftS i.action g).f n ≫ a = a ≫ (leftS i.action g).f m) :
    Induced y L a.hom :=
  induce L (linearize (y := y) a.hom (by
    intro g x
    rw [sing_act,sing_act]
    exact congrArg (fun f => f x) (ha g)))

theorem coefficientHomotopies : LocalSpec.Framed.coefficientHomotopies.{u,v} := by
  intro Y Z _ _ _ f y _ P ω lp i L
  refine ⟨singularModule i,sing_act i,
    fun n => induce L (upLinear i n),fun n => induce L (downLinear i n),
    fun n m => induceCell i L n m ((CCell i.B).d n m)
      (fun g => ((cellularAction i.action).act g).comm n m),
    fun n m => induceSing i L n m ((Sing i.B).d n m) (fun g => (leftS i.action g).comm n m),
    fun n m => induceCell i L n m _ (fun g => i.cmp.cells g n m),
    fun n m => induceSing i L n m _ (fun g => i.cmp.singular g n m),?_,?_,?_⟩
  · intro n m
    apply inducedSquare
    intro x
    simp only [up,inCoords,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact congrArg (fun f => f ((coords i n).symm x)) (i.cmp.e.hom.comm n m)
  · intro n m
    apply inducedSquare
    intro x
    simp only [down,inCoords,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact congrArg (coords i m) (congrArg (fun f => f x) (i.cmp.e.inv.comm n m))
  intro n
  constructor
  · apply inducedRetracts
    intro x
    obtain ⟨z,rfl⟩ := (coords i n).surjective x
    simp only [up,down,inCoords,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rw [← map_add,← map_add]
    exact congrArg (coords i n) (congrArg (fun f => f z) (i.cmp.e.homotopyHomInvId.comm n))
  · apply inducedRetracts
    intro x
    simp only [up,down,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact congrArg (fun f => f x) (i.cmp.e.homotopyInvHomId.comm n)

end IndexGeometry.TOP08.LocalCoefficients.Framed

namespace IndexGeometry.TOP08.LocalCoefficients
open LocalSpec P202Specs.Topology JointTopology.Homotopy.HCover.Spec DeckSpec
set_option backward.isDefEq.respectTransparency false
universe u w

theorem regularDual : LocalSpec.regularDual.{u,w} := by
  intro X _ b C _ _
  let := fibreModule b (regular b)
  let t := (loopCoords b).trans (bar (G := Pi1 X b))
  have ht (g : Pi1 X b) (a : (regular b).F b) :
      t (unitG b g • a) = unitG b g • t a := by
    have h : unitG b g • a = (regular b).transport (pathClass g⁻¹) a := by
      change action b (regular b) (MonoidAlgebra.single g 1) a = _
      rw [action,MonoidAlgebra.lift_single,one_smul]
      rfl
    rw [h,smul_eq_mul,AddEquiv.trans_apply,AddEquiv.trans_apply,regularAction,
      DeckChains.bar_mul,unitG,DeckChains.bar_single,inv_inv]
  have hs (r : groupRing b) (a : (regular b).F b) : t (r • a) = r • t a := by
    induction r using MonoidAlgebra.induction_on with
    | of g => exact ht g a
    | add x y hx hy => rw [add_smul,map_add,hx,hy,add_smul]
    | smul k x hx => rw [smul_assoc,map_zsmul,hx,smul_assoc]
  let l : (regular b).F b ≃ₗ[groupRing b] groupRing b := t.toLinearEquiv hs
  obtain ⟨e,he⟩ := cochainHom b (regular b) C
  let j : (C →ₗ[groupRing b] (regular b).F b) ≃+ (C →ₗ[groupRing b] groupRing b) :=
    { toFun := fun h => l.toLinearMap.comp h
      invFun := fun h => l.symm.toLinearMap.comp h
      left_inv := fun h => LinearMap.ext fun x => l.symm_apply_apply (h x)
      right_inv := fun h => LinearMap.ext fun x => l.apply_symm_apply (h x)
      map_add' := fun _ _ => LinearMap.ext fun _ => map_add l _ _ }
  exact ⟨e.trans j,fun f c => congrArg t (he f c)⟩
end IndexGeometry.TOP08.LocalCoefficients

namespace IndexGeometry.TOP08.LocalCoefficients.Singular
open LocalSpec LocalSpec.Singular LocalSpec.Framed LocalCoefficients.Framed
open scoped TensorProduct
attribute [local instance 2000] TensorProduct.instModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
universe u v w s r

theorem projectionFormula : LocalSpec.Singular.projectionFormula.{u,v,w,s,r} := by
  intro X _ b A B K Y Z U V W U' V' W' f hu hv hw Δ Δ' hΔ hΔ' p q n e
    _ _ _ _ _ _ m h h' F G c c' hF hG hh hc hc' z
  induction z using balancedInduction b B with
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure a x =>
    rw [hF,hc,hc',Framed.normalize_apply,Framed.normalize_apply,
      relativeNatural f hu hv hw Δ Δ' hΔ hΔ']
    induction Δ e x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul v w =>
      rw [TensorProduct.map_tmul,rebase_pure,rebase_pure]
      simp only [canonPure,front_tmul,hG,hh]

theorem productFormula : LocalSpec.Singular.productFormula.{u,v,w} := by
  intro X _ b A B C D E F Y U V W T P Q l r a d hl hr ha hd p q t _ _ _ _ _ _
    ac ab be dc h k cup ca cb cd compat hc hca hcb hcd z
  induction z using balancedInduction b C with
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure u x =>
    obtain ⟨c,rfl⟩ := π_surj Y U _ x
    rw [hca,hcd,Framed.normalize_apply,Framed.normalize_apply]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single s k =>
      rw [← Finsupp.smul_single_one s k]
      unfold Represents at hl hr ha hd
      unfold IsFrontCap at hcb
      simp only [map_zsmul,hl,hr,ha,hd,aw_single,TensorProduct.map_tmul,rebase_pure,
        canonPure,front_tmul,hcb,hc,Framed.normalize_apply,
        P202.CupProduct.interval_interval,Nat.zero_add,Nat.add_zero,compat]
      rfl

end IndexGeometry.TOP08.LocalCoefficients.Singular

namespace IndexGeometry.TOP08.LocalCoefficients.Framed
open LocalSpec LocalSpec.Framed DeckSpec JointTopology.CellComparison
open JointTopology.CellChains CategoryTheory P202Specs.RelativeSingularChains P202Specs.SingularChains
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
universe u v

theorem pullbackMap : LocalSpec.Framed.pullbackMap.{u,v} := by
  intro Y Z W _ _ _ _ _ y g t _ _ P Q ω η lp lq i j ht
  have h : Set.MapsTo (liftMap y g t) i.B.carrier j.B.carrier := by
    rw [i.carrier,j.carrier]
    exact fun _ hz => ht hz
  have equiv (s z) : liftMap y g t ((i.action.act s).map z) =
      (j.action.act s).map (liftMap y g t z) := by
    rw [i.acts,j.acts]
    rfl
  refine ⟨h,equiv,?_⟩
  intro mi mj hi hj L n
  let F : total i.B ⟶ total j.B := ⟨TopCat.ofHom (liftMap y g t),h⟩
  let R := relativeFunctor (chainFunctor ℤ ℤ)
  let T : S i n →ₗ[ℤ] S j n := ((R.map F).f n).hom
  have nat (s x) : T (unitG y s • x) = unitG y s • T x := by
    have sq : leftS i.action s ≫ R.map F = R.map F ≫ leftS j.action s := by
      unfold leftS JointTopology.CellComparison.push
      rw [← R.map_comp,← R.map_comp]
      exact congrArg R.map (PairMap.ext _ _ (by ext z; exact equiv s z))
    rw [hi,hj]
    exact congrArg (fun f => f.f n x) sq
  exact ⟨induce L (linearize (y := y) T nat)⟩

end IndexGeometry.TOP08.LocalCoefficients.Framed

namespace IndexGeometry.TOP08.LocalCoefficients.Singular
open LocalSpec LocalSpec.Singular LocalSpec.Framed LocalCoefficients.Framed
open scoped TensorProduct
attribute [local instance 2000] TensorProduct.instModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
universe u v w s r

theorem boundaryFormula : LocalSpec.Singular.boundaryFormula.{u,v,w,s,r} := by
  intro X _ b A B K Y U V W Δ hΔ p q _ _ _ _ _ _ m h dh D E c cl cr hd he hh hc hl hr z
  induction z using balancedInduction b B with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,map_add E,smul_add,add_add_add_comm (cl x) _ (cl y)]
  | pure a x =>
    rw [hd,hc,hl,hr,Framed.normalize_apply,Framed.normalize_apply,Framed.normalize_apply,
      relativeBoundary Δ hΔ,map_add,map_zsmul,map_add,map_zsmul]
    congr 1
    · induction Δ (p := p+1) (q := q) (by omega) x using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add,hu,hv]
      | tmul u v =>
        simp only [TensorProduct.map_tmul,LinearMap.id_apply,rebase_pure,canonPure,front_tmul,hh]
    · apply congrArg (fun t => (-1 : ℤ)^p • t)
      induction Δ (p := p) (q := q+1) (by omega) x using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add,hu,hv]
      | tmul u v =>
        simp only [TensorProduct.map_tmul,LinearMap.id_apply,rebase_pure,canonPure,front_tmul,he]

end IndexGeometry.TOP08.LocalCoefficients.Singular
