import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CupCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts

noncomputable section
open CategoryTheory Opposite Classical
open scoped TensorProduct Simplicial DirectSum
open JointTopology.LocalSystems
open P202Specs.SingularChains (Simplex)
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.AlexanderWhitney
open Top03Specs.LocalSingular (simplexArrow precompose postcompose vertex)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JointTopology.CupCap
open CupCapSpec
universe u v w t
abbrev cup : CupCapSpec.cupType.{u,v,w} := @CupCapSpec.cupValue.{u,v,w}
abbrev cap : CupCapSpec.capType.{u,v,w} := @CupCapSpec.capValue.{u,v,w}
abbrev external : CupCapSpec.externalType.{u,v,w} := @CupCapSpec.externalValue.{u,v,w}
abbrev pairing : CupCapSpec.pairingType.{u,v,w} := @CupCapSpec.pairingValue.{u,v,w}
variable {R : Type u} [CommRing R] {X Y : TopCat.{w}}
  {L K M : System.{u,v} R X} {p q r n : ℕ} {D : ModuleCat.{v} R}

lemma cap_gen (h : p+q=n) (a : Cochain L p) (s : Simplex X n) (m : Fiber K s) :
    CupCapSpec.cap K h a (generator K s m) =
      generator (tensor K L) (interval s p q (by omega))
        (along (tensor K L) (intervalInclusion p q n (by omega)) s
          (m ⊗ₜ[R] readFace a (intervalInclusion 0 p n (by omega)) s)) := by
  unfold CupCapSpec.cap generator
  rw [DirectSum.toModule_lof]
  rfl

lemma pair_gen (e : tensor K L ⟶ constant X D) (a : Cochain L n)
    (s : Simplex X n) (m : Fiber K s) :
    CupCapSpec.pairing e a (generator K s m) =
      e.app ⟨vertex s 0⟩ (m ⊗ₜ[R] a s) := by
  unfold CupCapSpec.pairing generator
  rw [DirectSum.toModule_lof]
  rfl

theorem naturality : naturalityType.{u,v,w} := by
  intro R _ X Y f L K p q a b
  refine ⟨rfl, ?_⟩
  intro c
  induction c using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | of s m =>
    change push _ _ _ (CupCapSpec.cap _ _ _ (generator (pullback f K) s m)) =
      CupCapSpec.cap _ _ _ (push _ _ _ (generator (pullback f K) s m))
    rw [cap_gen]
    unfold push generator
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, LinearMap.comp_apply,
      LinearMap.comp_apply]
    rw [show DirectSum.lof R _ (fun s : Simplex Y (p+q) => Fiber K s) = generator K from rfl,
      cap_gen]
    rfl

theorem linearity : linearityType.{u,v,w} := by
  intro R _ X L K p q
  refine ⟨⟨LinearMap.mk₂ R (fun a b => CupCapSpec.cup rfl a b) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩,
    ⟨{ toFun := fun a => CupCapSpec.cap K rfl a
       map_add' := ?_
       map_smul' := ?_ }, fun _ => rfl⟩, ?_⟩
  · intro a b c
    funext s
    simp only [CupCapSpec.cup, readFace, Pi.add_apply, map_add, TensorProduct.add_tmul]
  · intro r a b
    funext s
    simp only [CupCapSpec.cup, readFace, Pi.smul_apply, map_smul]
    rfl
  · intro a b c
    funext s
    simp only [CupCapSpec.cup, readFace, Pi.add_apply, map_add, TensorProduct.tmul_add]
  · intro r a b
    funext s
    simp only [CupCapSpec.cup, readFace, Pi.smul_apply, map_smul, TensorProduct.tmul_smul]
  · intro a b
    apply DirectSum.linearMap_ext
    intro s
    apply LinearMap.ext; intro m
    change CupCapSpec.cap K rfl (a+b) (generator K s m) = CupCapSpec.cap K rfl a (generator K s m) + CupCapSpec.cap K rfl b (generator K s m)
    simp only [cap_gen, readFace, Pi.add_apply, map_add, TensorProduct.tmul_add]
  · intro r a
    apply DirectSum.linearMap_ext
    intro s
    apply LinearMap.ext; intro m
    change CupCapSpec.cap K rfl (r • a) (generator K s m) = r • CupCapSpec.cap K rfl a (generator K s m)
    simp only [cap_gen, readFace, Pi.smul_apply, map_smul, TensorProduct.tmul_smul]
  · intro D e
    refine ⟨{ toFun := fun a => CupCapSpec.pairing e a
              map_add' := ?_
              map_smul' := ?_ }, fun _ => rfl⟩
    · intro a b
      apply DirectSum.linearMap_ext
      intro s
      apply LinearMap.ext; intro m
      change CupCapSpec.pairing e (a+b) (generator K s m) = CupCapSpec.pairing e a (generator K s m) + CupCapSpec.pairing e b (generator K s m)
      simp only [pair_gen, Pi.add_apply, TensorProduct.tmul_add, map_add]
    · intro r a
      apply DirectSum.linearMap_ext
      intro s
      apply LinearMap.ext; intro m
      change CupCapSpec.pairing e (r • a) (generator K s m) = r • CupCapSpec.pairing e a (generator K s m)
      simp only [pair_gen, Pi.smul_apply, TensorProduct.tmul_smul, map_smul]

lemma read_zero {P : Pair.{w}} {A : System.{u,v} R P.space}
    {a : Cochain A p} (ha : a ∈ vanishing P A p) (f : ⦋p⦌ ⟶ ⦋n⦌)
    {s : Simplex P.space n} (hs : inside P s) : readFace a f s = 0 := by
  unfold readFace
  rw [ha _ (fun x => hs ((SimplexCategory.toTop₀.map f) x)), map_zero]

theorem support : supportType.{u,v,w} := by
  intro R _ P L K D p q a b
  refine ⟨?_, ?_, ?_⟩
  · intro h s hs
    unfold CupCapSpec.cup
    rcases h with h|h
    · rw [read_zero h _ hs, TensorProduct.zero_tmul]
    · rw [read_zero h _ hs, TensorProduct.tmul_zero]
  · change supported P K (p+q) ≤ (supported P (tensor K L) q).comap (CupCapSpec.cap K rfl a)
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, m, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, cap_gen]
    exact Submodule.subset_span ⟨_, fun x => hs ((SimplexCategory.toTop₀.map
      (intervalInclusion p q (p+q) le_rfl)) x), _, rfl⟩
  · intro ha
    constructor
    · change supported P K (p+q) ≤ LinearMap.ker (CupCapSpec.cap K rfl a)
      apply Submodule.span_le.mpr
      rintro _ ⟨s, hs, m, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, cap_gen, read_zero ha _ hs,
        TensorProduct.tmul_zero, map_zero, map_zero]
    · intro e
      change supported P K p ≤ LinearMap.ker (CupCapSpec.pairing e a)
      apply Submodule.span_le.mpr
      rintro _ ⟨s, hs, m, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, pair_gen, ha s hs, TensorProduct.tmul_zero, map_zero]

lemma invariant (e : tensor K L ⟶ constant X D) (f : ⦋p⦌ ⟶ ⦋n⦌)
    (s : Simplex X n) (m : Fiber K s) (a : Cochain L p) :
    e.app ⟨vertex (precompose f.op s) 0⟩
      (along K f s m ⊗ₜ[R] a (precompose f.op s)) =
    e.app ⟨vertex s 0⟩ (m ⊗ₜ[R] readFace a f s) := by
  have h : ∀ l : Fiber L s, e.app ⟨vertex (precompose f.op s) 0⟩
      (along K f s m ⊗ₜ[R] along L f s l) = e.app ⟨vertex s 0⟩ (m ⊗ₜ[R] l) := by
    intro l
    exact congrArg (fun g : Fiber (tensor K L) s ⟶ D => g (m ⊗ₜ[R] l))
      (e.naturality (simplexArrow f.op s))
  rw [← h, readFace, LinearEquiv.apply_symm_apply]

theorem pairingLaws : pairingLawsType.{u,v,w} := by
  intro R _ X M L K D p q a
  constructor
  · intro e c
    induction c using DirectSum.induction_on with
    | zero => simp
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | of s m =>
      change CupCapSpec.pairing _ _ (generator M s m) =
        CupCapSpec.pairing _ _ (boundary M p (generator M s m))
      rw [Compare.boundary_gen, pair_gen, Compare.coboundary_eval, TensorProduct.tmul_sum,
        map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, pair_gen, TensorProduct.tmul_smul, map_zsmul]
      exact congrArg (fun x : D => (-1 : ℤ)^i.val • x)
        (invariant e (SimplexCategory.δ i) s m a).symm
  · intro e d h b c
    induction c using DirectSum.induction_on with
    | zero => simp
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | of s m =>
      change CupCapSpec.pairing _ _ (CupCapSpec.cap _ _ _ (generator M s m)) =
        CupCapSpec.pairing _ _ (generator M s m)
      rw [cap_gen, pair_gen, pair_gen]
      exact (invariant e (intervalInclusion p q (p+q) le_rfl) s
        (m ⊗ₜ[R] readFace a (intervalInclusion 0 p (p+q) (by omega)) s) b).trans (h _ _ _ _)

section
variable {S : Type t} [CommRing S] {A : System.{t,max v t} S X}

lemma ch_gen (f : Change L A) (s : Simplex X n) (m : Fiber L s) :
    chMap f n (generator L s m) = generator A s (f.app ⟨vertex s 0⟩ m) :=
  DirectSum.toAddMonoid_of _ _ _

lemma along_map (f : Change L A) (i : ⦋p⦌ ⟶ ⦋n⦌) (s : Simplex X n) (m : Fiber L s) :
    f.app ⟨vertex (precompose i.op s) 0⟩ (along L i s m) =
      along A i s (f.app ⟨vertex s 0⟩ m) :=
  f.comm (simplexArrow i.op s) m

lemma read_map (f : Change L A) (i : ⦋p⦌ ⟶ ⦋n⦌) (s : Simplex X n) (a : Cochain L p) :
    f.app ⟨vertex s 0⟩ (readFace a i s) = readFace (coMap f a) i s := by
  apply (along A i s).injective
  rw [← along_map, readFace, readFace, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  rfl

theorem scalar : scalarType.{u,v,w,t} := by
  intro R _ S _ X L K A B f g d h p q a b c
  constructor
  · funext s
    unfold coMap CupCapSpec.cup
    rw [h, read_map, read_map]
    rfl
  · induction c using DirectSum.induction_on with
    | zero => simp
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | of s m =>
      change chMap _ _ (CupCapSpec.cap _ _ _ (generator L s m)) =
        CupCapSpec.cap _ _ _ (chMap _ _ (generator L s m))
      rw [ch_gen, cap_gen, cap_gen, ch_gen]
      erw [along_map d (intervalInclusion q p (q+p) le_rfl) s, h, read_map]
end

lemma read_comp (a : Cochain L p) (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋q⦌ ⟶ ⦋n⦌)
    (s : Simplex X n) :
    (along L g s).symm (readFace a f (precompose g.op s)) = readFace a (f ≫ g) s := by
  let C := Top03Specs.LocalSingular.cosimplicialCochains (Compare.forgetSystem L)
  change L.map (Groupoid.inv (simplexArrow g.op s))
    (L.map (Groupoid.inv (simplexArrow f.op (precompose g.op s)))
      (a (precompose f.op (precompose g.op s)))) =
    L.map (Groupoid.inv (simplexArrow (f ≫ g).op s)) (a (precompose (f ≫ g).op s))
  simp only [Groupoid.inv_eq_inv]
  exact congrArg (fun h : C.obj ⦋p⦌ ⟶ C.obj ⦋n⦌ => h a s) (C.map_comp f g).symm

lemma read_cup (a : Cochain L p) (b : Cochain K q) (g : ⦋p+q⦌ ⟶ ⦋n⦌)
    (s : Simplex X n) :
    readFace (CupCapSpec.cup rfl a b) g s =
      readFace a (intervalInclusion 0 p (p+q) (by omega) ≫ g) s ⊗ₜ[R]
      readFace b (intervalInclusion p q (p+q) le_rfl ≫ g) s := by
  rw [← read_comp, ← read_comp]
  rfl

theorem assoc : assocType.{u,v,w} := by
  intro R _ X L K M p q r a b c s
  have h (a k : ℕ) (h : a+k ≤ p+q+r) (b l : ℕ) (h2 : b+l ≤ k) :
      intervalInclusion b l k h2 ≫ intervalInclusion a k (p+q+r) h =
      intervalInclusion (a+b) l (p+q+r) (by omega) := by
    ext j
    simp [intervalInclusion, Nat.add_assoc]
  simp only [CupCapSpec.cup, read_cup, h, Nat.zero_add, Nat.add_zero]
  rfl

theorem constants : constantType.{u,w} := by
  intro R _ X p q a b s r
  constructor
  · rw [(P202.CupProduct.cochainLaws R).1, Compare.evaluate_single, Compare.evaluate_single]
    rfl
  · rw [P202.CapProducts.formula, Compare.evaluate_single, cap_gen]
    let T := ModuleCat.of R (TensorProduct R R R)
    change Finsupp.mapRange.linearMap (TensorProduct.lid R R).toLinearMap
      (Compare.coordinates X T q (generator (constant X T) (interval s p q le_rfl)
        (r ⊗ₜ[R] (a (interval s 0 p (by omega)) : R)))) = _
    rw [Compare.coordinates_gen, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.mapRange_single (f := (TensorProduct.lid R R).toLinearMap)
      (hf := (TensorProduct.lid R R).toLinearMap.map_zero)

open P202.AlexanderWhitney
open SimplexCategory (δ)

lemma aw_sum {G : Type*} [AddCommGroup G] (p q : ℕ)
    (F : (⦋p⦌ ⟶ ⦋p+q+1⦌) → (⦋q⦌ ⟶ ⦋p+q+1⦌) → G) :
    (∑ i : Fin (p+q+2), (-1 : ℤ)^i.val •
      F (intervalInclusion 0 p (p+q) (by omega) ≫ δ i)
        (intervalInclusion p q (p+q) le_rfl ≫ δ i)) =
    (∑ i : Fin (p+2), (-1 : ℤ)^i.val •
      F (δ i ≫ intervalInclusion 0 (p+1) (p+q+1) (by omega))
        (intervalInclusion (p+1) q (p+q+1) (by omega))) +
    (-1 : ℤ)^p • ∑ i : Fin (q+2), (-1 : ℤ)^i.val •
      F (intervalInclusion 0 p (p+q+1) (by omega))
        (δ i ≫ intervalInclusion p (q+1) (p+q+1) (by omega)) := by
  rw [Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := q+1), sum_split p q]
  simp only [front_face_left, back_face_left, front_face_right, back_face_right,
    front_last, back_zero, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ,
    pow_zero, one_smul, pow_add, mul_smul, smul_add, Finset.smul_sum,
    neg_one_zsmul, smul_neg, pow_succ]
  abel

lemma read_d (a : Cochain L p) (g : ⦋p+1⦌ ⟶ ⦋n⦌) (s : Simplex X n) :
    readFace (coboundary L p a) g s =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • readFace a (δ i ≫ g) s := by
  unfold readFace
  rw [Compare.coboundary_eval, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun x : Fiber L s => (-1 : ℤ)^i.val • x) (read_comp a (δ i) g s)

lemma d_read (a : Cochain L p) (s : Simplex X (p+1)) :
    coboundary L p a s = ∑ i : Fin (p+2), (-1 : ℤ)^i.val • readFace a (δ i) s :=
  Compare.coboundary_eval L p a s

lemma cup_d (a : Cochain L p) (b : Cochain K q) :
    coboundary (tensor L K) (p+q) (CupCapSpec.cup rfl a b) =
    CupCapSpec.cup (by omega) (coboundary L p a) b +
      (-1 : ℤ)^p • CupCapSpec.cup (by omega) a (coboundary K q b) := by
  funext s
  rw [d_read, Pi.add_apply, Pi.smul_apply]
  simp only [read_cup]
  rw [aw_sum p q (fun f g => readFace a f s ⊗ₜ[R] readFace b g s)]
  simp only [CupCapSpec.cup, read_d, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]

def sendFace (L : System.{u,v} R X) (f : ⦋p⦌ ⟶ ⦋n⦌) (s : Simplex X n) :
    Fiber L s →ₗ[R] Chain L p :=
  (generator L (precompose f.op s)).comp (along L f s).toLinearMap

lemma send_comp {s : Simplex X n} (m : Fiber L s) (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) :
    sendFace L f (precompose g.op s) (along L g s m) = sendFace L (f ≫ g) s m := by
  let C := Top03Specs.LocalSingular.simplicialChains (Compare.forgetSystem L)
  have h := congrArg (fun h : C.obj (op ⦋n⦌) ⟶ C.obj (op ⦋p⦌) => h (generator L s m))
    (C.map_comp g.op f.op).symm
  change Top03Specs.LocalSingular.chainOperator (Compare.forgetSystem L) f.op
      (Top03Specs.LocalSingular.chainOperator (Compare.forgetSystem L) g.op
        (Top03Specs.LocalSingular.generator (Compare.forgetSystem L) s m)) =
    Top03Specs.LocalSingular.chainOperator (Compare.forgetSystem L) (g.op ≫ f.op)
        (Top03Specs.LocalSingular.generator (Compare.forgetSystem L) s m) at h
  simp only [Top03Specs.LocalSingular.chainOperator_generator] at h
  exact h

lemma send_d (s : Simplex X n) (m : Fiber L s) (g : ⦋q+1⦌ ⟶ ⦋n⦌) :
    boundary L q (sendFace L g s m) =
      ∑ i : Fin (q+2), (-1 : ℤ)^i.val • sendFace L (δ i ≫ g) s m := by
  change boundary L q (generator L _ (along L g s m)) = _
  rw [Compare.boundary_gen]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x : Chain L q => (-1 : ℤ)^i.val • x) (send_comp m (δ i) g)

lemma cap_send (a : Cochain L p) (s : Simplex X n) (m : Fiber K s) (g : ⦋p+q⦌ ⟶ ⦋n⦌) :
    CupCapSpec.cap K rfl a (sendFace K g s m) =
      sendFace (tensor K L) (intervalInclusion p q (p+q) le_rfl ≫ g) s
        (m ⊗ₜ[R] readFace a (intervalInclusion 0 p (p+q) (by omega) ≫ g) s) := by
  change CupCapSpec.cap K rfl a (generator K _ (along K g s m)) = _
  rw [cap_gen, ← send_comp, ← read_comp]
  change _ = sendFace (tensor K L) (intervalInclusion p q (p+q) le_rfl) (precompose g.op s)
    (along K g s m ⊗ₜ[R] along L g s ((along L g s).symm
      (readFace a (intervalInclusion 0 p (p+q) (by omega)) (precompose g.op s))))
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma cap_as_send (h : p+q=n) (a : Cochain L p) (s : Simplex X n) (m : Fiber K s) :
    CupCapSpec.cap K h a (generator K s m) =
      sendFace (tensor K L) (intervalInclusion p q n (by omega)) s
        (m ⊗ₜ[R] readFace a (intervalInclusion 0 p n (by omega)) s) :=
  cap_gen h a s m

lemma d_send (s : Simplex X (n+1)) (m : Fiber K s) :
    boundary K n (generator K s m) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • sendFace K (δ i) s m :=
  Compare.boundary_gen K n s m

theorem boundary : boundaryType.{u,v,w} := by
  intro R _ X L K p q a b
  refine ⟨cup_d a b, ?_⟩
  intro c
  induction c using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy =>
    simp only [map_add, hx, hy, add_sub_add_comm, smul_add]
  | of s m =>
    change LocalSystems.boundary _ q (CupCapSpec.cap _ _ _ (generator K s m)) =
      (-1 : ℤ)^p • (CupCapSpec.cap _ _ _ (LocalSystems.boundary K _ (generator K s m)) -
      CupCapSpec.cap _ _ _ (generator K s m))
    rw [cap_as_send, cap_as_send, send_d, d_send, map_sum]
    simp only [map_zsmul, cap_send]
    rw [aw_sum p q (fun f g => sendFace (tensor K L) g s (m ⊗ₜ[R] readFace a f s))]
    simp only [read_d, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_zsmul,
      add_sub_cancel_left, ← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

section Union
open LocalHomology LocalSmall
variable (L : System.{u,v} R X) (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
local notation "P" => DCupSpec.empty X
local notation "W" => (U ∪ V)
local notation "Q" => cut P W
local notation "A" => res P L W

def coverUV := binaryCover (X := (cut (⟨X,∅⟩ : Pair) (U ∪ V)).space)
  (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' V)
  (hu.preimage continuous_subtype_val) (hv.preimage continuous_subtype_val)
  (fun x => x.property)

def onUnion (n : ℕ) : Cochain L n →ₗ[R] RelativeCochain Q A n where
  toFun z := ⟨restrictAlong (incl P W).map z, fun _s hs =>
    False.elim (hs (Top03Specs.LocalSingular.initial _))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma onUnion_d (z : Cochain L n) :
    onUnion L U V (n+1) (coboundary L n z) =
      relativeCoboundary Q A n (onUnion L U V n z) := by
  apply Subtype.ext
  exact (((Compare.maps (L := A) (K := L) (incl P W).map n).2 (𝟙 _)).1.2 z).symm

lemma onUnion_surj (n : ℕ) : Function.Surjective (onUnion L U V n) := by
  intro z
  obtain ⟨b,hb⟩ := rest_surj P L W n z
  exact ⟨b.val,hb⟩

lemma onUnion_zero (z : Cochain L n) :
    onUnion L U V n z = 0 ↔ z ∈ vanishing ⟨X,W⟩ L n := by
  constructor
  · intro h s hs
    obtain ⟨t,rfl⟩ := (emb_mem P W s).mpr hs
    exact congrArg (fun b : RelativeCochain Q A n => b.val t) h
  · intro h
    exact Subtype.ext (funext fun s => h (emb P W s) ((emb_mem P W _).mp ⟨s,rfl⟩))

include hu hv in
lemma onUnion_null (z : Cochain L n) :
    onUnion L U V n z ∈ nullPart Q (coverUV U V hu hv) A n ↔
    z ∈ vanishing ⟨X,U⟩ L n ⊓ vanishing ⟨X,V⟩ L n := by
  constructor
  · intro h
    constructor
    · intro s hs
      obtain ⟨t,rfl⟩ := (emb_mem P W s).mpr (fun x => Or.inl (hs x))
      exact h t ⟨true,hs⟩
    · intro s hs
      obtain ⟨t,rfl⟩ := (emb_mem P W s).mpr (fun x => Or.inr (hs x))
      exact h t ⟨false,hs⟩
  · rintro ⟨h,k⟩ t ⟨i,hi⟩
    cases i
    · exact k (emb P W t) hi
    · exact h (emb P W t) hi

include hu hv in
lemma improve (z : Cochain L n) (hz : z ∈ vanishing ⟨X,U⟩ L n ⊓ vanishing ⟨X,V⟩ L n)
    (hd : coboundary L n z ∈ vanishing ⟨X,W⟩ L (n+1)) :
    ∃ y ∈ vanishing ⟨X,W⟩ L n, coboundary L n y = coboundary L n z ∧
      exactIn L U V n (z-y) := by
  obtain ⟨_,p,h,_,hh,hp,_,h0,hs⟩ := cochains_result Q (coverUV U V hu hv) A
  have hz' := hp n _ ((onUnion_null L U V hu hv z).mpr hz)
  have hd' := (onUnion_zero L U V _).mpr hd
  rw [onUnion_d] at hd'
  cases n with
  | zero =>
    have e := h0 (onUnion L U V 0 z)
    rw [hz', sub_zero, hd', map_zero] at e
    exact ⟨z,(onUnion_zero L U V _).mp e,rfl,sub_self _⟩
  | succ n =>
    have e := hs n (onUnion L U V (n+1) z)
    rw [hz', sub_zero, hd', map_zero, add_zero] at e
    obtain ⟨b,hb⟩ := onUnion_surj L U V n (h n (onUnion L U V (n+1) z))
    refine ⟨z - coboundary L n b, (onUnion_zero L U V _).mp ?_, ?_, ?_⟩
    · rw [map_sub, onUnion_d, hb, ← e, sub_self]
    · rw [map_sub, (Compare.absolute L n).1.2.2.2, sub_zero]
    · exact ⟨b,(onUnion_null L U V hu hv _).mp (hb.symm ▸ hh n _), (sub_sub_cancel _ _).symm⟩

theorem union : CupCapSpec.unionType.{u,v,w} := by
  intro R _ X L U V hu hv n z hz
  constructor
  · intro h
    obtain ⟨y,hy,hd,e⟩ := improve L U V hu hv z h (hz.symm ▸ (vanishing _ _ _).zero_mem)
    exact ⟨y,hy,hd.trans hz,e⟩
  · intro h e
    cases n with
    | zero => exact e
    | succ n =>
      obtain ⟨b,hb,rfl⟩ := e
      obtain ⟨y,hy,hd,_⟩ := improve L U V hu hv b hb h
      exact ⟨y,⟨hy,hy⟩,hd⟩
end Union
section Switch
open LocalSmall
open P202Specs.CupProduct (DiagonalHomotopy chainDiagonal)
open P202Specs.SingularChains (face)
abbrev Hdiag := DiagonalHomotopy.{0,0} ℤ

def probe (s : Simplex X n) (a : Cochain L p) : C n p →ₗ[ℤ] Fiber L s where
  toFun x := test L s p x a
  map_add' := by intros; rw [map_add, LinearMap.add_apply]
  map_smul' := by intros; rw [map_smul, LinearMap.smul_apply]; rfl

def both (s : Simplex X n) (a : Cochain L p) (b : Cochain K q) :
    Summand ℤ (LocalSmall.D n) (LocalSmall.D n) p q →ₗ[ℤ] Fiber (tensor L K) s :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun x y =>
    probe s a x ⊗ₜ[R] probe s b y)
    (by intros; rw [map_add, TensorProduct.add_tmul])
    (by intros; rw [map_zsmul, ← TensorProduct.smul_tmul'])
    (by intros; rw [map_add, TensorProduct.tmul_add])
    (by intros; rw [map_zsmul, TensorProduct.tmul_smul]))

lemma both_tmul (s : Simplex X n) (a : Cochain L p) (b : Cochain K q) (x : C n p) (y : C n q) :
    both s a b (x ⊗ₜ[ℤ] y) = test L s p x a ⊗ₜ[R] test K s q y b := rfl

lemma both_d (s : Simplex X n) (a : Cochain L p) (b : Cochain K q)
    (ha : coboundary L p a = 0) (hb : coboundary K q b = 0)
    (x : Summand ℤ (LocalSmall.D n) (LocalSmall.D n) (p+1) q) (y : Summand ℤ (LocalSmall.D n) (LocalSmall.D n) p (q+1)) :
    both s a b (leftBoundary ℤ _ _ p q x + (-1 : ℤ)^p • rightBoundary ℤ _ _ p q y) = 0 := by
  have hl : both s a b (leftBoundary ℤ _ _ p q x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,zero_add]
    | tmul c d =>
      change both s a b (bd n p c ⊗ₜ[ℤ] d) = _
      rw [both_tmul, test_bd, ha, map_zero, TensorProduct.zero_tmul]
  have hr : both s a b (rightBoundary ℤ _ _ p q y) = 0 := by
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,zero_add]
    | tmul c d =>
      change both s a b (c ⊗ₜ[ℤ] bd n q d) = _
      rw [both_tmul, test_bd, hb, map_zero, TensorProduct.tmul_zero]
  rw [map_add, map_zsmul, hl, hr, smul_zero, zero_add]

lemma both_face (s : Simplex X (n+1)) (a : Cochain L p) (b : Cochain K q)
    (i : Fin (n+2)) (x : Summand ℤ (LocalSmall.D n) (LocalSmall.D n) p q) :
    both s a b (TensorProduct.map (injectFace i p) (injectFace i q) x) =
      (faceTransport (tensor L K) i s).symm (both (face i s) a b x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul c d =>
    rw [TensorProduct.map_tmul, both_tmul, both_tmul, test_inj, test_inj]
    rfl

def primitive (H : Hdiag) (h : p+q=n+1) (a : Cochain L p) (b : Cochain K q) :
    Cochain (tensor L K) n :=
  fun s => both s a b (H.hom (LocalSmall.D n) n (unitC n) ⟨(p,q),h⟩)

lemma primitive_zero (H : Hdiag) (h : p+q=n+1) (a : Cochain L p) (b : Cochain K q)
    (U : Set X) (ha : a ∈ vanishing ⟨X,U⟩ L p ∨ b ∈ vanishing ⟨X,U⟩ K q) :
    primitive H h a b ∈ vanishing ⟨X,U⟩ (tensor L K) n := by
  intro s hs
  unfold primitive
  generalize H.hom _ _ _ _ = z
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | tmul c d =>
    rw [both_tmul]
    rcases ha with ha|ha
    · rw [test_eq_zero L s c a (fun t _ => ha _ (fun x => hs (Top03Specs.LocalSingular.realize t x))),
        TensorProduct.zero_tmul]
    · rw [test_eq_zero K s d b (fun t _ => ha _ (fun x => hs (Top03Specs.LocalSingular.realize t x))),
        TensorProduct.tmul_zero]

lemma both_diag (h : p+q=n) (s : Simplex X n) (a : Cochain L p) (b : Cochain K q) :
    both s a b (chainDiagonal ℤ (LocalSmall.D n) n (unitC n) ⟨(p,q),h⟩) =
      CupCapSpec.cup h a b s := by
  unfold unitC
  rw [P202.CupProduct.chainDiagonal_single, one_smul, both_tmul, test_single, test_single]
  rfl

lemma both_swap (h : p+q=n) (s : Simplex X n) (a : Cochain L p) (b : Cochain K q) :
    both s a b (P202Specs.CupProduct.interchange ℤ (LocalSmall.D n) n
      (chainDiagonal ℤ (LocalSmall.D n) n (unitC n)) ⟨(p,q),h⟩) =
      (-1 : ℤ)^(p*q) • flipCoeffs (CupCapSpec.cup ((Nat.add_comm q p).trans h) b a) s := by
  change both s a b ((-1 : ℤ)^(p*q) • (TensorProduct.comm ℤ (C n q) (C n p))
    (chainDiagonal ℤ (LocalSmall.D n) n (unitC n) ⟨(q,p),(Nat.add_comm q p).trans h⟩)) = _
  unfold unitC
  rw [map_zsmul, P202.CupProduct.chainDiagonal_single, one_smul, TensorProduct.comm_tmul,
    both_tmul, test_single, test_single]
  rfl

lemma hom_face (H : Hdiag) (i : Fin (n+2)) :
    H.hom (LocalSmall.D (n+1)) n (Finsupp.single (face i (unitS (n+1))) 1) =
      totalMap ℤ (inc i) (inc i) (n+1) (H.hom (LocalSmall.D n) n (unitC n)) := by
  have e := LinearMap.congr_fun (H.naturality (inc i) n) (unitC n)
  erw [LinearMap.comp_apply, LinearMap.comp_apply, unitC,
    P202.SingularChains.chainMap_single] at e
  exact e.symm

lemma both_total (h : p+q=n) (s : Simplex X n) (a : Cochain L p) (b : Cochain K q)
    (ha : coboundary L p a = 0) (hb : coboundary K q b = 0)
    (z : Total ℤ (LocalSmall.D n) (LocalSmall.D n) (n+1)) :
    both s a b (totalBoundary ℤ _ _ n z ⟨(p,q),h⟩) = 0 :=
  both_d s a b ha hb (z ⟨(p+1,q),by omega⟩) (z ⟨(p,q+1),by omega⟩)

lemma hom_d (H : Hdiag) (h : p+q=n+1) (s : Simplex X (n+1))
    (a : Cochain L p) (b : Cochain K q) :
    both s a b (H.hom (LocalSmall.D (n+1)) n
      (P202Specs.CupProduct.chainBoundary ℤ _ n (unitC (n+1))) ⟨(p,q),h⟩) =
      coboundary (tensor L K) n (primitive H h a b) s := by
  erw [Compare.coboundary_eval, P202Specs.CupProduct.chainBoundary, unitC,
    P202.SingularChains.boundary_single]
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, hom_face]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x : Fiber (tensor L K) s => (-1 : ℤ)^i.val • x)
    (both_face s a b i (H.hom (LocalSmall.D n) n (unitC n) ⟨(p,q),h⟩))

lemma switch_aux (H : Hdiag) (h : p+q=n) (a : Cochain L p) (b : Cochain K q)
    (U V : Set X) (hu : a ∈ vanishing ⟨X,U⟩ L p) (hv : b ∈ vanishing ⟨X,V⟩ K q)
    (ha : coboundary L p a = 0) (hb : coboundary K q b = 0) :
    exactIn (tensor L K) U V n (CupCapSpec.cup h a b - (-1 : ℤ)^(p*q) •
      flipCoeffs (CupCapSpec.cup ((Nat.add_comm q p).trans h) b a)) := by
  cases n with
  | zero =>
    change _ = (0 : Cochain (tensor L K) 0)
    funext s
    have e := congrArg (fun z : Total ℤ (LocalSmall.D 0) (LocalSmall.D 0) 0 => both s a b (z ⟨(p,q),h⟩))
      (LinearMap.congr_fun (H.zero (LocalSmall.D 0)) (unitC 0))
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, map_sub,
      both_diag, both_swap, both_total h s a b ha hb] at e
    exact e
  | succ n =>
    refine ⟨primitive H h a b, ⟨primitive_zero H h a b U (.inl hu),
      primitive_zero H h a b V (.inr hv)⟩, ?_⟩
    funext s
    have e := congrArg (fun z : Total ℤ (LocalSmall.D (n+1)) (LocalSmall.D (n+1)) (n+1) =>
      both s a b (z ⟨(p,q),h⟩)) (LinearMap.congr_fun (H.succ (LocalSmall.D (n+1)) n) (unitC (n+1)))
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, Pi.sub_apply,
      Pi.add_apply, map_sub, map_add, both_diag, both_swap, both_total h s a b ha hb,
      zero_add, hom_d] at e
    exact e.symm

theorem interchange : interchangeType.{u,v,w} := by
  intro R _ X L K U V p q a b hu hv ha hb
  obtain ⟨H⟩ := P202.CupProduct.diagonalHomotopy.{0,0} ℤ
  exact switch_aux H rfl a b U V hu hv ha hb
end Switch
section BaseChange
variable {S : Type t} [CommRing S] (φ : R →+* S)

def extendUnit (L : System.{u,v} R X) : Change L (LocalSystems.extend φ L) where
  app x := by
    letI := φ.toAlgebra
    exact (TensorProduct.mk R S (L.obj x) 1).toAddMonoidHom
  comm := by intros; rfl

def extendPair (L K : System.{u,v} R X) :
    Change (tensor L K) (tensor (LocalSystems.extend φ L) (LocalSystems.extend φ K)) where
  app x := by
    letI := φ.toAlgebra
    exact (TensorProduct.AlgebraTensorModule.distribBaseChange R S (L.obj x) (K.obj x)).toLinearMap.toAddMonoidHom.comp
      (TensorProduct.mk R S (TensorProduct R (L.obj x) (K.obj x)) 1).toAddMonoidHom
  comm := by
    intro x y g z
    change TensorProduct R (L.obj x) (K.obj x) at z
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul => rfl

theorem baseChange (L K : System.{u,v} R X) (a : Cochain L p) (b : Cochain K q)
    (c : Chain L (q+p)) :
    coMap (extendPair φ L K) (CupCapSpec.cup rfl a b) =
      CupCapSpec.cup rfl (coMap (extendUnit φ L) a) (coMap (extendUnit φ K) b) ∧
    chMap (extendPair φ L K) p (CupCapSpec.cap L rfl b c) =
      CupCapSpec.cap (LocalSystems.extend φ L) rfl (coMap (extendUnit φ K) b)
        (chMap (extendUnit φ L) (q+p) c) :=
  scalar L K _ _ (extendUnit φ L) (extendUnit φ K) (extendPair φ L K)
    (fun _ _ _ => rfl) p q a b c
end BaseChange

/-- Naturality of evaluation with respect to a space map. -/
theorem pairing_natural {A B : System.{u,v} R Y} (f : X ⟶ Y)
    (e : tensor A B ⟶ constant Y D) (b : Cochain B n) (c : Chain (pullback f A) n) :
    CupCapSpec.pairing (K := pullback f A) (L := pullback f B) (D := D)
      (Functor.whiskerLeft (FundamentalGroupoid.map f.hom) e) (restrictAlong f b) c =
    CupCapSpec.pairing e b (push f (K := A) (𝟙 _) n c) := by
  induction c using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | of s m =>
    change CupCapSpec.pairing _ _ (generator (pullback f A) s m) =
      CupCapSpec.pairing _ _ (push _ _ _ (generator (pullback f A) s m))
    rw [Compare.push_gen, pair_gen, pair_gen]
    rfl

theorem pairing_change {S : Type t} [CommRing S] {A B : System.{t,max v t} S X}
    {E : ModuleCat.{max v t} S} (f : Change K A) (g : Change L B)
    (e : tensor K L ⟶ constant X D) (d : tensor A B ⟶ constant X E)
    (k : D →+ E) (h : ∀ x m l, k (e.app x (m ⊗ₜ[R] l)) =
      d.app x (f.app x m ⊗ₜ[S] g.app x l)) (a : Cochain L n) (c : Chain K n) :
    k (CupCapSpec.pairing e a c) = CupCapSpec.pairing d (coMap g a) (chMap f n c) := by
  induction c using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | of s m =>
    change k (CupCapSpec.pairing _ _ (generator K s m)) =
      CupCapSpec.pairing _ _ (chMap _ _ (generator K s m))
    rw [ch_gen, pair_gen, pair_gen]
    exact h _ _ _
end JointTopology.CupCap
