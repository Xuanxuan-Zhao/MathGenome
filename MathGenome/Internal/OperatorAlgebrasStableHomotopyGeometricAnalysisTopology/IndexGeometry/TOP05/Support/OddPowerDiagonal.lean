import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerDiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Products

noncomputable section
open CategoryTheory P202Specs.SingularChains
open P202Specs.AlexanderWhitney (postSimplex interval)
universe w
namespace IndexGeometry.TOP05.OddDiagonal
open OddDiagonalSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Cyclic
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
lemma step_map (p j : ℕ) (t : Module.End ℤ V) (u : Module.End ℤ W) (f : V →ₗ[ℤ] W)
    (hf : ∀ x, f (t x) = u (f x)) (x : V) :
    f (step p j t x) = step p j u (f x) := by
  unfold step
  split
  · simp [hf]
  · simp only [LinearMap.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    clear hi
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,hf,ih]

end Cyclic
variable {X Y Z : TopCat.{w}} {n : ℕ}

@[simp] lemma extend_single {A B : Type*} [AddCommGroup B] (f : A → B) (a : A) :
    extend f (Finsupp.single a 1) = f a := by simp [extend]

lemma on_basis {A B : Type*} [AddCommGroup B] {f g : (A →₀ ℤ) →ₗ[ℤ] B}
    (h : ∀ a, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g :=
  (Finsupp.basisSingleOne : Module.Basis A ℤ _).ext h

def transport (f : X ⟶ Y) (a : Cell X) : Cell Y := ⟨a.1,postSimplex f _ a.2⟩

@[simp] lemma push_pure (f : X ⟶ Y) (l : Word X) :
    push f (pureWord l) = pureWord (l.map (transport f)) := by
  simp [push,pureWord]; rfl

lemma push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (z : Tensor X) :
    push (f ≫ g) z = push g (push f z) := by
  suffices e : push (f ≫ g) = (push g).comp (push f) from DFunLike.congr_fun e z
  apply on_basis
  intro l
  change push _ (pureWord l) = push _ (push _ (pureWord l))
  simp only [push_pure,List.map_map]
  rfl

theorem naturality : OddDiagonalSpec.naturality.{w} := by
  intro x X Y f n s
  exact push_comp s.down f (x n)

@[simp] lemma degree_map (f : X ⟶ Y) (l : Word X) :
    degree (l.map (transport f)) = degree l := by
  simp only [degree,List.map_map]
  rfl

lemma push_t (f : X ⟶ Y) (z : Tensor X) :
    push f (t X z) = t Y (push f z) := by
  suffices e : (push f).comp (t X) = (t Y).comp (push f) from DFunLike.congr_fun e z
  apply on_basis
  intro l
  change push f (t X (pureWord l)) = t Y (push f (pureWord l))
  rw [push_pure]
  cases l <;> simp only [t,pureWord,extend_single,List.map_cons,List.map_nil,rotateWord,
    map_zsmul] <;> simp [push,transport,degree,List.map_map,Function.comp_def]; rfl

lemma push_prepend (f : X ⟶ Y) (a : Cell X) (z : Tensor X) :
    push f (prepend a z) = prepend (transport f a) (push f z) := by
  suffices e : (push f).comp (prepend a) = (prepend (transport f a)).comp (push f) from
    DFunLike.congr_fun e z
  apply on_basis
  intro l
  simp [push,prepend,transport]

lemma push_first (f : X ⟶ Y) (a : Cell X) (l : Word X) :
    push f (firstD l a) = firstD (l.map (transport f)) (transport f a) := by
  obtain ⟨_|m,s⟩ := a
  · simp [firstD,transport]
  change push f (firstD l ⟨m+1,s⟩) = firstD _ ⟨m+1,postSimplex f _ s⟩
  simp only [firstD,P202.SingularChains.boundary_single,map_sum,map_zsmul,extend_single,
    push_pure,List.map_cons]
  rfl

lemma push_d (f : X ⟶ Y) (z : Tensor X) :
    push f (dT X z) = dT Y (push f z) := by
  suffices e : (push f).comp (dT X) = (dT Y).comp (push f) from DFunLike.congr_fun e z
  apply on_basis
  intro l
  change push f (dT X (pureWord l)) = dT Y (push f (pureWord l))
  rw [push_pure]
  simp only [pureWord,dT,extend_single]
  induction l with
  | nil => simp [boundaryWord]
  | cons a l ih =>
    simp only [List.map_cons,boundaryWord,map_add,push_first,map_zsmul,push_prepend,ih]
    rfl

lemma push_append (f : X ⟶ Y) (z : Tensor X) (s : Simplex X n) :
    push f (appendCell n z (Finsupp.single s 1)) =
      appendCell n (push f z) (Finsupp.single (postSimplex f n s) 1) := by
  suffices e : (push f).comp ((appendCell n).flip (Finsupp.single s 1)) =
      ((appendCell n).flip (Finsupp.single (postSimplex f n s) 1)).comp (push f) from
    DFunLike.congr_fun e z
  apply on_basis
  intro l
  simp only [LinearMap.comp_apply,LinearMap.flip_apply,appendCell,extend_single]
  rw [push_pure]
  simp [push, pureWord, transport]; rfl

lemma push_aw (f : X ⟶ Y) (k : ℕ) (s : Simplex X n) :
    push f (awIter X k n (Finsupp.single s 1)) =
      awIter Y k n (Finsupp.single (postSimplex f n s) 1) := by
  induction k generalizing n with
  | zero => simp [awIter,push_pure,transport]
  | succ k ih =>
    simp only [awIter,LinearMap.sum_apply,RelativeLaws.cup_single,LinearMap.id_apply,
      map_sum,push_append,ih,P202.AlexanderWhitney.post_interval]

lemma realize_start (X : TopCat.{w}) (p n : ℕ) :
    realize (start p) X n = awIter X (p-1) n := by
  apply on_basis
  intro s
  simp only [realize,extend_single,value,start]
  exact push_aw (X := Model n) (Y := X) (n := n) s.down (p-1) (ULift.up (𝟙 _))

lemma value_diff (x : Family.{w}) (r : ℕ) (s : Simplex X (n+1)) :
    value (diff r x) s = dT X (value x s) -
      (-1 : ℤ)^r • realize x X n (boundary ℤ ℤ X n (Finsupp.single s 1)) := by
  simp only [value,diff,cofaces,map_sub,map_zsmul,LinearMap.sum_apply,
    LinearMap.smul_apply,map_sum,realize,P202.SingularChains.boundary_single,extend_single]
  refine congrArg₂ (· - ·) (push_d (X := Model (n+1)) (Y := X) s.down _) (congrArg (fun z => (-1 : ℤ)^r • z) ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z => (-1 : ℤ)^i.val • z) (push_comp (SimplexCategory.toTop.map (SimplexCategory.δ i)) (show Model (n+1) ⟶ X from s.down) (x n)).symm

theorem evaluation : OddDiagonalSpec.evaluation.{w} := by
  intro p _ _ A X n
  refine ⟨by rw [A.initial,realize_start],?_⟩
  intro r z
  suffices e : (dT X).comp (realize (A.D (r+1)) X (n+1)) -
      (-1 : ℤ)^(r+1) • (realize (A.D (r+1)) X n).comp (show Chains ℤ X (n+1) →ₗ[ℤ] Chains ℤ X n from boundary ℤ ℤ X n) =
      (step p r (t X)).comp (realize (A.D r) X (n+1)) from DFunLike.congr_fun e z
  apply on_basis
  intro s
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply]
  have h := value_diff (A.D (r+1)) (r+1) s
  rw [A.higher] at h
  simp only [realize,extend_single] at h ⊢
  refine h.symm.trans ?_
  exact Cyclic.step_map p r _ _ (push (show Model (n+1) ⟶ X from s.down)) (push_t _) (A.D r (n+1))

@[simp] lemma degree_cons (a : Cell X) (l : Word X) :
    degree (a::l) = a.1 + degree l := by simp [degree]
@[simp] lemma degree_append (l m : Word X) :
    degree (l ++ m) = degree l + degree m := by simp [degree]
@[simp] lemma degree_nil : degree ([] : Word X) = 0 := rfl

lemma piece_pure (l : Word X) {k m : ℕ} (hk : l.length = k) (hm : degree l = m) :
    pureWord l ∈ piece X k m := Finsupp.single_mem_supported ℤ 1 ⟨hk,hm⟩

lemma piece_induction {z : Tensor X} {k m : ℕ} (hz : z ∈ piece X k m)
    {P : Tensor X → Prop} (zero : P 0)
    (basis : ∀ l : Word X, l.length = k → degree l = m → P (pureWord l))
    (add : ∀ a b, P a → P b → P (a+b)) (mul : ∀ (r : ℤ) a, P a → P (r • a)) : P z := by
  rw [piece,Finsupp.supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,rfl⟩ := hx
    exact basis l hl.1 hl.2
  | zero => exact zero
  | add _ _ _ _ ha hb => exact add _ _ ha hb
  | smul r a _ h => exact mul r a h

lemma push_piece (f : X ⟶ Y) {z : Tensor X} {k m : ℕ} (hz : z ∈ piece X k m) :
    push f z ∈ piece Y k m := by
  refine piece_induction hz (P := fun z => push f z ∈ piece Y k m) (by simp) ?_ (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r a ha => by rw [map_zsmul]; exact Submodule.smul_mem _ r ha)
  intro l hl hd
  rw [push_pure]
  exact piece_pure _ (by simpa) (by simpa)

lemma aw_piece (k : ℕ) (s : Simplex X n) :
    awIter X k n (Finsupp.single s 1) ∈ piece X (k+1) n := by
  induction k generalizing n with
  | zero =>
    rw [awIter,extend_single]
    exact piece_pure _ rfl (by simp)
  | succ k ih =>
    rw [awIter,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [RelativeLaws.cup_single,LinearMap.id_apply]
    refine piece_induction (P := fun z => appendCell i.val.2 z (Finsupp.single (interval s i.val.1 i.val.2 (by have := i.property; omega)) 1) ∈ piece X (k+2) n) (ih (interval s 0 i.val.1 (by have := i.property; omega)))
      (by simp) ?_ (fun a b ha hb => by simp only [map_add,LinearMap.add_apply]; exact add_mem ha hb)
      (fun r a ha => by simp only [map_zsmul,LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha)
    intro l hl hd
    simp only [appendCell,pureWord,extend_single]
    exact piece_pure _ (by simp [hl]) (by simp [hd,i.property])

lemma t_block (l m : Word X) :
    (t X ^ l.length) (pureWord (l ++ m)) =
      (-1 : ℤ)^(degree l * degree m) • pureWord (m ++ l) := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    have ht : t X (pureWord (a :: (l ++ m))) =
        (-1 : ℤ)^(a.1 * degree (l ++ m)) • pureWord ((l ++ m) ++ [a]) := by
      simp only [t,pureWord,extend_single,rotateWord]
    rw [List.length_cons,pow_succ,Module.End.mul_apply,List.cons_append,ht,map_zsmul,
      List.append_assoc,ih,smul_smul,← pow_add]
    simp only [degree_append,degree_cons,degree_nil,add_zero,List.append_assoc,List.singleton_append]
    rw [show a.1 * (degree l + degree m) + degree l * (degree m + a.1) =
      (a.1 + degree l) * degree m + 2 * (degree l * a.1) by ring,pow_add,pow_mul]
    norm_num

lemma period {z : Tensor X} {k m : ℕ} (hz : z ∈ piece X k m) :
    (t X ^ k) z = z := by
  refine piece_induction hz (P := fun z => (t X ^ k) z = z) (map_zero _) ?_ (fun a b ha hb => by rw [map_add,ha,hb])
    (fun r a ha => by rw [map_zsmul,ha])
  intro l hl _
  simpa [hl] using t_block l []

lemma d_cofaces (z : Tensor (Model.{w} n)) :
    dT _ (cofaces n z) = cofaces n (dT _ z) := by
  simp only [cofaces,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun v => (-1 : ℤ)^i.val • v) (push_d _ z).symm

lemma cofaces_piece {z : Tensor (Model.{w} n)} {k m : ℕ} (hz : z ∈ piece _ k m) :
    cofaces n z ∈ piece _ k m := by
  simp only [cofaces,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (push_piece _ hz)

def onModel (z : Tensor (Model.{w} n)) (X : TopCat.{w}) : Co X n (Tensor X) :=
  extend fun s => push (show Model n ⟶ X from s.down) z

lemma onModel_cofaces (z : Tensor (Model.{w} n)) (X : TopCat.{w}) :
    onModel (cofaces n z) X =
      (onModel z X).comp (boundary ℤ ℤ X n) := by
  apply on_basis
  intro s
  change onModel (cofaces n z) X (Finsupp.single s 1) = onModel z X (boundary ℤ ℤ X n (Finsupp.single s 1))
  simp only [onModel,extend_single,cofaces,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_zsmul,P202.SingularChains.boundary_single]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun v => (-1 : ℤ)^i.val • v)
    (push_comp (SimplexCategory.toTop.map (SimplexCategory.δ i))
      (show Model (n+1) ⟶ X from s.down) z).symm

lemma push_id (z : Tensor X) : push (𝟙 X) z = z := by
  suffices e : push (𝟙 X) = LinearMap.id from DFunLike.congr_fun e z
  apply on_basis
  intro l
  change push _ (pureWord l) = pureWord l
  rw [push_pure,show transport (𝟙 X) = id from rfl,List.map_id]

lemma cofaces_squared (z : Tensor (Model.{w} n)) :
    cofaces (n+1) (cofaces n z) = 0 := by
  let X := Model.{w} (n+2)
  let s : Simplex X (n+2) := ULift.up (𝟙 _)
  have e : onModel (cofaces (n+1) (cofaces n z)) X (Finsupp.single s 1) = 0 := by
    rw [onModel_cofaces,onModel_cofaces,LinearMap.comp_assoc,
      P202.SingularChains.boundary_squared,LinearMap.comp_zero,LinearMap.zero_apply]
  rw [onModel,extend_single] at e
  exact (push_id _).symm.trans e

/-- Positive-degree exactness required on the individual standard simplices. -/
def Vertical : Prop := ∀ n k m (z : Tensor (Model.{w} n)), z ∈ piece _ k m → 0 < m →
  dT _ z = 0 → ∃ y ∈ piece _ k (m+1), dT _ y = z

lemma lifting_of_vertical (V : Vertical.{w}) : OddDiagonalSpec.lifting.{w} := by
  classical
  intro k r x hx hc h0
  obtain ⟨z,hz,hz'⟩ := h0
  let fill (n : ℕ) (a : Tensor (Model.{w} n)) :=
    if h : ∃ y ∈ piece (Model n) k (n+(r+1)), dT _ y = a then h.choose else 0
  let y : Family.{w} := Nat.rec z fun n b =>
    fill (n+1) (x (n+1) + (-1 : ℤ)^(r+1) • cofaces n b)
  have H : ∀ n, y n ∈ piece _ k (n+(r+1)) ∧ diff (r+1) y n = x n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [zero_add]; exact hz,hz'⟩
    | succ n ih =>
      let a := x (n+1) + (-1 : ℤ)^(r+1) • cofaces n (y n)
      have ha : a ∈ piece _ k (n+1+r) := by
        apply add_mem (hx _)
        apply Submodule.smul_mem
        rw [show n+1+r = n+(r+1) by omega]
        exact cofaces_piece ih.1
      have he : cofaces n (dT _ (y n)) = cofaces n (x n) := by
        rw [← ih.2]
        cases n with
        | zero => rfl
        | succ n => simp only [diff,map_sub,map_zsmul,cofaces_squared,smul_zero,sub_zero]
      have hc' : dT _ (x (n+1)) - (-1 : ℤ)^r • cofaces n (x n) = 0 := congrFun hc (n+1)
      have h : ∃ b ∈ piece (Model (n+1)) k (n+1+(r+1)), dT _ b = a := by
        rw [← Nat.add_assoc]
        apply V _ _ _ a ha (by omega)
        dsimp only [a]
        rw [map_add,map_zsmul,d_cofaces,he,pow_succ,mul_neg_one,neg_smul,← sub_eq_add_neg,hc']
      have hh : fill (n+1) a ∈ piece _ k (n+1+(r+1)) ∧ dT _ (fill (n+1) a) = a := by
        unfold fill
        rw [dite_eq_left h]
        exact h.choose_spec
      exact ⟨hh.1,sub_eq_iff_eq_add.mpr hh.2⟩
  exact ⟨y,fun n => (H n).1,funext fun n => (H n).2⟩

open AlgebraicTopology HomologicalComplex
section Contraction
variable (X : TopCat.{w}) [ContractibleSpace X]

abbrev bd (n : ℕ) : Chains ℤ X (n+1) →ₗ[ℤ] Chains ℤ X n := boundary ℤ ℤ X n

lemma positive_fill (n : ℕ) (z : Chains ℤ X (n+1)) (hz : bd X n z = 0) :
    ∃ y, bd X (n+1) y = z := by
  have hex : (complex ℤ ℤ X).ExactAt (n+1) :=
    ((complex ℤ ℤ X).exactAt_iff_isZero_homology _).mpr
      (P202.CupProduct.contractible_positive_homology ℤ X _ (by omega))
  have hsc := ((complex ℤ ℤ X).exactAt_iff' (n+2) (n+1) n (by simp) (by simp)).mp hex
  exact (ShortComplex.moduleCat_exact_iff _).mp hsc z hz

def gen {X : TopCat.{w}} {n : ℕ} (s : Simplex X n) : Chains ℤ X n := Finsupp.single s 1

lemma cone_base : ∃ (b : Simplex X 0) (c : Chains ℤ X 0 →ₗ[ℤ] Chains ℤ X 1),
    ∀ s, bd X 0 (c (gen s)) = gen s - gen b := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let f : X ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)
  let b : Simplex X 0 := ULift.up (TopCat.ofHom (ContinuousMap.const _ x))
  let h := P202.PrismHomotopy.chainPrism ℤ ℤ (show TopCat.Homotopy f (𝟙 X) from H.symm)
  refine ⟨b,(h.hom 0 1).hom,?_⟩
  intro s
  have e := h.comm 0
  rw [dNext_eq_zero _ _ (by simp), prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp),
    zero_add] at e
  have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (gen s)
  have hpost (g : X ⟶ X) : ((chainMap ℤ ℤ g).f 0).hom (gen s) = gen (postSimplex g 0 s) :=
    P202.SingularChains.chainMap_single ℤ ℤ g 0 s 1
  exact eq_sub_iff_add_eq.mpr ((congrArg (fun z : Chains ℤ X 0 => bd X 0 ((h.hom 0 1).hom (gen s)) + z) (hpost f).symm).trans (he.symm.trans (hpost (𝟙 X))))

structure Cone where
  base : Simplex X 0
  c : ∀ m, Chains ℤ X m →ₗ[ℤ] Chains ℤ X (m+1)
  zero : ∀ s, bd X 0 (c 0 (gen s)) = gen s - gen base
  succ : ∀ m z, bd X (m+1) (c (m+1) z) = z - c m (bd X m z)

lemma cone_exists : Nonempty (Cone X) := by
  classical
  obtain ⟨b,c₀,h₀⟩ := cone_base X
  let lift (m : ℕ) (z : Chains ℤ X (m+1)) :=
    if h : ∃ y, bd X (m+1) y = z then h.choose else 0
  let c : ∀ m, Chains ℤ X m →ₗ[ℤ] Chains ℤ X (m+1) :=
    Nat.rec c₀ fun m u => extend fun s => lift m (gen s - u (bd X m (gen s)))
  refine ⟨b,c,h₀,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    suffices e : (bd X (m+1)).comp (c (m+1)) = LinearMap.id - (c m).comp (bd X m) from
      fun z => DFunLike.congr_fun e z
    apply on_basis
    intro s
    have hz : bd X m (gen s - c m (bd X m (gen s))) = 0 := by
      rw [map_sub]
      cases m with
      | zero =>
        change bd X 0 (gen s) - bd X 0 (c₀ (bd X 0 (gen s))) = 0
        have e : bd X 0 (gen s) = gen (face 0 s) - gen (face 1 s) := by
          exact (P202.SingularChains.boundary_single ℤ ℤ X 0 s 1).trans (by simp [gen,Fin.sum_univ_two,sub_eq_add_neg])
        rw [e,map_sub,map_sub,h₀,h₀]
        abel
      | succ m =>
        have e : bd X m (bd X (m+1) (gen s)) = 0 :=
          DFunLike.congr_fun (P202.SingularChains.boundary_squared ℤ ℤ X m) (gen s)
        rw [ih m (by omega),e,map_zero,sub_zero,sub_self]
    have he := positive_fill X m _ hz
    change bd X (m+1) (extend (fun u => lift m (gen u - c m (bd X m (gen u))))
      (Finsupp.single s 1)) = gen s - c m (bd X m (gen s))
    rw [extend_single]
    unfold lift
    rw [dite_eq_left he]
    exact he.choose_spec
end Contraction

def front (m : ℕ) : Chains ℤ X m →ₗ[ℤ] Module.End ℤ (Tensor X) :=
  extend fun s => prepend ⟨m,s⟩

@[simp] lemma front_gen (s : Simplex X n) (z : Tensor X) :
    front n (gen s) z = prepend ⟨n,s⟩ z := by rw [front,gen,extend_single]

@[simp] lemma prepend_pure (a : Cell X) (l : Word X) :
    prepend a (pureWord l) = pureWord (a :: l) := by simp [prepend,pureWord]

@[simp] lemma d_pure (l : Word X) : dT X (pureWord l) = boundaryWord l := by
  rw [dT,pureWord,extend_single]

lemma first_front (s : Simplex X (n+1)) (l : Word X) :
    firstD l ⟨n+1,s⟩ = front n (bd X n (gen s)) (pureWord l) := by
  have e : (extend fun z => pureWord (⟨n,z⟩ :: l)) = (front n).flip (pureWord l) := by
    apply on_basis
    intro a
    rw [extend_single,LinearMap.flip_apply,front,extend_single,prepend_pure]
  rw [firstD,e]
  rfl

lemma d_front (z : Chains ℤ X (n+1)) (v : Tensor X) :
    dT X (front (n+1) z v) =
      front n (bd X n z) v + (-1 : ℤ)^(n+1) • front (n+1) z (dT X v) := by
  suffices e : (dT X).comp ((front (n+1)).flip v) =
      ((front n).flip v).comp (bd X n) + (-1 : ℤ)^(n+1) • (front (n+1)).flip (dT X v) from
    DFunLike.congr_fun e z
  apply on_basis
  intro s
  suffices h : (dT X).comp (prepend ⟨n+1,s⟩) =
      front n (bd X n (gen s)) + (-1 : ℤ)^(n+1) • (prepend ⟨n+1,s⟩).comp (dT X) by
    simp only [LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.add_apply,
      LinearMap.smul_apply,front,extend_single]
    exact DFunLike.congr_fun h v
  apply on_basis
  intro l
  change dT X (prepend _ (pureWord l)) = front _ _ (pureWord l) + (-1 : ℤ)^(n+1) • prepend _ (dT X (pureWord l))
  rw [prepend_pure,d_pure,d_pure,boundaryWord,first_front]

lemma d_vertex (b : Simplex X 0) (v : Tensor X) :
    dT X (prepend ⟨0,b⟩ v) = prepend ⟨0,b⟩ (dT X v) := by
  suffices e : (dT X).comp (prepend ⟨0,b⟩) = (prepend ⟨0,b⟩).comp (dT X) from
    DFunLike.congr_fun e v
  apply on_basis
  intro l
  change dT X (prepend _ (pureWord l)) = prepend _ (dT X (pureWord l))
  simp [boundaryWord,firstD]

namespace Cone
variable (C : Cone X)
def homWord : Word X → Tensor X
  | [] => 0
  | ⟨0,s⟩ :: l => front 1 (C.c 0 (gen s)) (pureWord l) + prepend ⟨0,C.base⟩ (homWord l)
  | ⟨m+1,s⟩ :: l => front (m+2) (C.c (m+1) (gen s)) (pureWord l)

def hom : Module.End ℤ (Tensor X) := extend C.homWord

@[simp] lemma hom_pure (l : Word X) : C.hom (pureWord l) = C.homWord l := by
  rw [hom,pureWord,extend_single]

lemma hom_zero (s : Simplex X 0) (v : Tensor X) :
    C.hom (prepend ⟨0,s⟩ v) = front 1 (C.c 0 (gen s)) v + prepend ⟨0,C.base⟩ (C.hom v) := by
  suffices e : C.hom.comp (prepend ⟨0,s⟩) =
      front 1 (C.c 0 (gen s)) + (prepend ⟨0,C.base⟩).comp C.hom from DFunLike.congr_fun e v
  apply on_basis
  intro l
  change C.hom (prepend _ (pureWord l)) = front _ _ (pureWord l) + prepend _ (C.hom (pureWord l))
  rw [prepend_pure,hom_pure,hom_pure,homWord]

lemma hom_pos (s : Simplex X (n+1)) (v : Tensor X) :
    C.hom (prepend ⟨n+1,s⟩ v) = front (n+2) (C.c (n+1) (gen s)) v := by
  suffices e : C.hom.comp (prepend ⟨n+1,s⟩) = front (n+2) (C.c (n+1) (gen s)) from
    DFunLike.congr_fun e v
  apply on_basis
  intro l
  change C.hom (prepend _ (pureWord l)) = front _ _ (pureWord l)
  rw [prepend_pure,hom_pure,homWord]

lemma hom_boundary (s : Simplex X (n+1)) (l : Word X) :
    C.hom (firstD l ⟨n+1,s⟩) = front (n+1) (C.c n (bd X n (gen s))) (pureWord l) := by
  rw [first_front]
  have e : bd X n (gen s) = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • gen (face i s) :=
    P202.SingularChains.boundary_single ℤ ℤ X n s 1
  rw [e]
  cases n with
  | zero =>
    simp only [Nat.reduceAdd,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,
      neg_one_zsmul,← sub_eq_add_neg,map_sub,LinearMap.sub_apply,front_gen,hom_zero]
    abel
  | succ n =>
    simp only [map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,front_gen,hom_pos]

lemma hom_eq (l : Word X) (hl : 0 < degree l) :
    dT X (C.homWord l) + C.hom (boundaryWord l) = pureWord l := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    obtain ⟨_|m,s⟩ := a
    · simp only [degree_cons,zero_add] at hl
      have e := congrArg (prepend ⟨0,C.base⟩) (ih hl)
      rw [map_add] at e
      simp only [homWord,boundaryWord,firstD,zero_add,pow_zero,one_smul,map_add,d_front,
        C.zero,map_sub,LinearMap.sub_apply,front_gen,d_pure,pow_one,neg_one_zsmul,
        d_vertex,hom_zero]
      rw [← prepend_pure]
      linear_combination (norm := abel) e
    · simp only [homWord,boundaryWord,map_add,map_zsmul,d_front,C.succ,map_sub,
        LinearMap.sub_apply,front_gen,d_pure,prepend_pure,hom_boundary,hom_pos]
      rw [pow_succ _ (m+1),mul_neg_one,neg_smul]
      abel
end Cone

lemma prepend_piece (a : Cell X) {z : Tensor X} {k m : ℕ} (hz : z ∈ piece X k m) :
    prepend a z ∈ piece X (k+1) (a.1+m) := by
  refine piece_induction hz (P := fun v => prepend a v ∈ piece X (k+1) (a.1+m))
    (by simp) ?_ (fun u v hu hv => by rw [map_add]; exact add_mem hu hv)
    (fun r v hv => by rw [map_zsmul]; exact Submodule.smul_mem _ _ hv)
  intro l hl hd
  rw [prepend_pure]
  exact piece_pure _ (by simp [hl]) (by simp [hd])

lemma front_piece (z : Chains ℤ X n) (l : Word X) :
    front n z (pureWord l) ∈ piece X (l.length+1) (n+degree l) := by
  rw [← z.sum_single]
  simp only [Finsupp.sum,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro s _
  rw [show Finsupp.single s (z s) = z s • gen s by simp [gen],
    map_zsmul,LinearMap.smul_apply,front_gen]
  exact Submodule.smul_mem _ _ (prepend_piece _ (piece_pure _ rfl rfl))

lemma Cone.hom_piece (C : Cone X) (l : Word X) :
    C.homWord l ∈ piece X l.length (degree l + 1) := by
  induction l with
  | nil => simp [homWord]
  | cons a l ih =>
    obtain ⟨_|m,s⟩ := a
    · simp only [homWord,degree_cons,zero_add,List.length_cons]
      apply add_mem
      · rw [add_comm (degree l)]
        exact front_piece _ _
      · simpa only [zero_add] using prepend_piece (⟨0,C.base⟩ : Cell X) ih
    · simp only [homWord,degree_cons,List.length_cons]
      rw [show m+1+degree l+1 = m+2+degree l by omega]
      exact front_piece _ _

theorem vertical : Vertical.{w} := by
  intro n k m z hz hm hc
  let : ContractibleSpace (Model.{w} n) := P202.CupProduct.DiagonalModels.model_contractible n
  obtain ⟨C⟩ := cone_exists (Model.{w} n)
  refine ⟨C.hom z,?_,?_⟩
  · refine piece_induction hz (P := fun v => C.hom v ∈ piece _ k (m+1))
      (by simp) ?_ (fun u v hu hv => by rw [map_add]; exact add_mem hu hv)
      (fun r v hv => by rw [map_zsmul]; exact Submodule.smul_mem _ _ hv)
    intro l hl hd
    rw [C.hom_pure,← hl,← hd]
    exact C.hom_piece l
  · suffices e : dT _ (C.hom z) + C.hom (dT _ z) = z by simpa [hc] using e
    refine piece_induction hz (P := fun v => dT _ (C.hom v) + C.hom (dT _ v) = v)
      (by simp) ?_ ?_ ?_
    · intro l _ hd
      rw [C.hom_pure,d_pure]
      exact C.hom_eq _ (hd.symm ▸ hm)
    · intro u v hu hv
      simp only [map_add]
      rw [add_add_add_comm,hu,hv]
    · intro r v hv
      simp only [map_zsmul,← smul_add,hv]

theorem lifting : OddDiagonalSpec.lifting.{w} := lifting_of_vertical vertical

def lastD : Cell X → Module.End ℤ (Tensor X)
  | ⟨0,_⟩ => 0
  | ⟨m+1,s⟩ => (appendCell m).flip (bd X m (gen s))

def snoc (a : Cell X) : Module.End ℤ (Tensor X) := (appendCell a.1).flip (gen a.2)
@[simp] lemma snoc_pure (a : Cell X) (l : Word X) :
    snoc a (pureWord l) = pureWord (l ++ [a]) := by
  simp only [snoc,LinearMap.flip_apply,gen,pureWord,appendCell,extend_single]

lemma last_prepend (a b : Cell X) (v : Tensor X) :
    lastD a (prepend b v) = prepend b (lastD a v) := by
  obtain ⟨_|m,s⟩ := a
  · simp [lastD]
  have e : bd X m (gen s) = ∑ i : Fin (m+2), (-1 : ℤ)^i.val • gen (face i s) :=
    P202.SingularChains.boundary_single ℤ ℤ X m s 1
  suffices h : (lastD ⟨m+1,s⟩).comp (prepend b) = (prepend b).comp (lastD ⟨m+1,s⟩) from
    DFunLike.congr_fun h v
  apply on_basis
  intro l
  change lastD ⟨m+1,s⟩ (prepend b (pureWord l)) = prepend b (lastD ⟨m+1,s⟩ (pureWord l))
  rw [lastD,e,prepend_pure]
  simp only [map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.flip_apply,
    appendCell,pureWord,extend_single,gen]
  simp [prepend]

lemma first_sum (s : Simplex X (n+1)) (l : Word X) :
    firstD l ⟨n+1,s⟩ = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • pureWord (⟨n,face i s⟩ :: l) := by
  simp only [firstD,P202.SingularChains.boundary_single,map_sum,map_zsmul,extend_single]

lemma last_sum (s : Simplex X (n+1)) (l : Word X) :
    lastD ⟨n+1,s⟩ (pureWord l) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • pureWord (l ++ [⟨n,face i s⟩]) := by
  have e : bd X n (gen s) = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • gen (face i s) :=
    P202.SingularChains.boundary_single ℤ ℤ X n s 1
  rw [lastD,e]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.flip_apply,map_sum,map_zsmul,appendCell,gen,pureWord,extend_single]

lemma d_snoc (a : Cell X) (l : Word X) :
    dT X (snoc a (pureWord l)) =
    snoc a (dT X (pureWord l)) + (-1 : ℤ)^degree l • lastD a (pureWord l) := by
  induction l with
  | nil =>
    obtain ⟨_|m,s⟩ := a
    · simp [boundaryWord,firstD,lastD]
    · simp [boundaryWord,first_sum,last_sum]
  | cons b l ih =>
    have e : firstD (l ++ [a]) b = snoc a (firstD l b) := by
      obtain ⟨_|m,s⟩ := b
      · simp [firstD]
      · simp only [first_sum,map_sum,map_zsmul,snoc_pure,List.cons_append]
    have h : ∀ z, snoc a (prepend b z) = prepend b (snoc a z) := by
      suffices E : (snoc a).comp (prepend b) = (prepend b).comp (snoc a) from
        fun z => DFunLike.congr_fun E z
      apply on_basis
      intro m
      change snoc a (prepend b (pureWord m)) = prepend b (snoc a (pureWord m))
      simp
    rw [snoc_pure,List.cons_append,d_pure,boundaryWord,e,← d_pure,← snoc_pure,ih,
      d_pure (b::l),boundaryWord,degree_cons,pow_add,mul_smul,← prepend_pure b l,last_prepend]
    simp only [map_add,map_zsmul,h,smul_add,add_assoc,d_pure]

lemma boundary_zero : ∀ v : Word X, degree v = 0 → boundaryWord v = 0 := by
      intro v
      induction v with
      | nil => simp [boundaryWord]
      | cons b v hv =>
        obtain ⟨_|n,s⟩ := b
        · simp [degree_cons,boundaryWord,firstD]
          exact fun h => by rw [hv h,map_zero]
        · simp

lemma boundary_piece (l : Word X) :
    ∀ m, degree l = m+1 → boundaryWord l ∈ piece X l.length m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro m hm
    rw [degree_cons] at hm
    rw [boundaryWord,List.length_cons]
    apply add_mem
    · obtain ⟨_|n,s⟩ := a
      · simp [firstD]
      · rw [first_sum]
        apply Submodule.sum_mem
        intro i _
        apply Submodule.smul_mem
        exact piece_pure _ rfl (by simp only [degree_cons]; dsimp at hm; omega)
    · apply Submodule.smul_mem
      by_cases hl : degree l = 0
      · rw [boundary_zero l hl,map_zero]
        exact zero_mem _
      · rw [show m = a.1+(degree l-1) by omega]
        exact prepend_piece _ (ih _ (by omega))

@[simp] lemma t_cons (a : Cell X) (l : Word X) :
    t X (pureWord (a::l)) = (-1 : ℤ)^(a.1 * degree l) • snoc a (pureWord l) := by
  rw [snoc_pure,t,pureWord,extend_single,rotateWord]

lemma t_first (a : Cell X) (l : Word X) :
    t X (firstD l a) = (-1 : ℤ)^(a.1 * degree l) •
      ((-1 : ℤ)^degree l • lastD a (pureWord l)) := by
  obtain ⟨_|m,s⟩ := a
  · simp [firstD,lastD]
  · rw [first_sum,last_sum,smul_smul,← pow_add]
    simp only [map_sum,map_zsmul,t_cons,snoc_pure,Finset.smul_sum]
    rw [show (m+1)*degree l + degree l = m*degree l + 2*degree l by ring,
      pow_add,pow_mul]
    norm_num
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm]

lemma t_tail (a : Cell X) (l : Word X) :
    (-1 : ℤ)^a.1 • t X (prepend a (boundaryWord l)) =
      (-1 : ℤ)^(a.1 * degree l) • snoc a (boundaryWord l) := by
  cases h : degree l with
  | zero =>
    simp [boundary_zero l h]
  | succ m =>
    refine piece_induction (boundary_piece l m h) (P := fun v =>
      (-1 : ℤ)^a.1 • t X (prepend a v) = (-1 : ℤ)^(a.1 * (m+1)) • snoc a v)
      (by simp) ?_ ?_ ?_
    · intro v _ hv
      rw [prepend_pure,t_cons,hv,smul_smul,← pow_add,Nat.mul_succ,add_comm]
    · intro v w hv hw
      simp only [map_add,smul_add,hv,hw]
    · intro r v hv
      simp only [map_zsmul]
      rw [smul_comm _ r,hv,smul_comm r]

lemma d_rotate (z : Tensor X) : dT X (t X z) = t X (dT X z) := by
  suffices e : (dT X).comp (t X) = (t X).comp (dT X) from DFunLike.congr_fun e z
  apply on_basis
  intro l
  change dT X (t X (pureWord l)) = t X (dT X (pureWord l))
  cases l with
  | nil => simp [t,pureWord,rotateWord,dT,boundaryWord]
  | cons a l =>
    rw [t_cons,map_zsmul,d_snoc,d_pure (a::l),boundaryWord,map_add,map_zsmul,t_first,t_tail,
      smul_add,add_comm,d_pure]

lemma rotate_piece {k m : ℕ} {z : Tensor X} (hz : z ∈ piece X k m) :
    t X z ∈ piece X k m := by
  refine piece_induction hz (P := fun v => t X v ∈ piece X k m)
    (by simp) ?_ (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r v hv => by rw [map_zsmul]; exact Submodule.smul_mem _ _ hv)
  intro l hl hd
  cases l with
  | nil =>
    have e : t X (pureWord []) = pureWord [] := by rw [t,pureWord,extend_single,rotateWord]; rfl
    rw [e]
    exact piece_pure _ hl hd
  | cons a l =>
    rw [t_cons,snoc_pure]
    apply Submodule.smul_mem
    exact piece_pure _ (by simpa) (by simpa [add_comm] using hd)

variable {p r : ℕ} {x y : Family.{w}}

lemma coeff_grade (j : ℕ) (hx : homogeneous p r x) : homogeneous p r (coeff p j x) := by
  intro n
  simp only [coeff,step]
  split
  · exact sub_mem (rotate_piece (hx n)) (hx n)
  · rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i hi
    clear hi
    induction i with
    | zero => exact hx n
    | succ i ih => rw [pow_succ',Module.End.mul_apply]; exact rotate_piece ih

lemma coeff_sq (j : ℕ) (hx : homogeneous p r x) : coeff p (j+1) (coeff p j x) = 0 := by
  funext n
  change (step p (j+1) (t (Model.{w} n)) * step p j (t (Model.{w} n))) (x n) = 0
  unfold step
  split_ifs with h k k
  · omega
  · rw [mul_geom_sum,LinearMap.sub_apply,period (hx n)]; exact sub_self _
  · rw [geom_sum_mul,LinearMap.sub_apply,period (hx n)]; exact sub_self _
  · omega

lemma cofaces_t (z : Tensor (Model.{w} n)) :
    cofaces n (t _ z) = t _ (cofaces n z) := by
  simp only [cofaces,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun v => (-1 : ℤ)^i.val • v) (push_t _ z)

lemma diff_coeff (r p j : ℕ) (x : Family.{w}) :
    diff r (coeff p j x) = coeff p j (diff r x) := by
  funext n
  cases n with
  | zero => exact Cyclic.step_map _ _ _ _ _ d_rotate _
  | succ n =>
    simp only [diff,coeff,map_sub,map_zsmul]
    rw [Cyclic.step_map _ _ _ _ _ d_rotate,Cyclic.step_map _ _ _ _ _ cofaces_t]

@[simp] lemma coeff_zero (p j : ℕ) : coeff p j (0 : Family.{w}) = 0 := by
  funext n
  simp [coeff]

lemma coeff_sub (p j : ℕ) (x y : Family.{w}) :
    coeff p j (x-y) = coeff p j x - coeff p j y := by
  funext n
  simp [coeff]

lemma diff_sub (r : ℕ) (x y : Family.{w}) : diff r (x-y) = diff r x - diff r y := by
  funext n
  cases n <;> simp [diff,smul_sub]; abel

lemma grade_sub (hx : homogeneous p r x) (hy : homogeneous p r y) :
    homogeneous p r (x-y) := fun n => sub_mem (hx n) (hy n)

def primitive (p r : ℕ) (x : Family.{w}) : Family.{w} := by
  classical
  exact if h : ∃ y, homogeneous p (r+1) y ∧ diff (r+1) y = x then h.choose else 0

lemma primitive_spec (hx : homogeneous p r x) (hc : diff r x = 0)
    (h : r = 0 → x 0 = 0) :
    homogeneous p (r+1) (primitive p r x) ∧ diff (r+1) (primitive p r x) = x := by
  have hz : ∃ z ∈ piece (Model 0) p (r+1), dT _ z = x 0 := by
    by_cases hr : r = 0
    · exact ⟨0,zero_mem _,by rw [map_zero,h hr]⟩
    · exact vertical 0 p r (x 0) (by simpa using hx 0) (by omega) (congrFun hc 0)
  have he := lifting p r x hx hc hz
  unfold primitive
  rw [dite_eq_left he]
  exact he.choose_spec

theorem comparison : OddDiagonalSpec.comparison.{w} := by
  intro p _ _ A B
  let H : ℕ → Family.{w} := Nat.rec 0 fun j z =>
    primitive p (j+1) (A.D (j+1) - B.D (j+1) - coeff p j z)
  have h0 : diff 1 (H 0) = A.D 0 - B.D 0 := by
    rw [A.initial,B.initial,sub_self]
    funext n
    change diff 1 0 n = 0
    cases n <;> simp [diff]
  have h : ∀ j, homogeneous p (j+1) (H j) ∧
      (∀ i, j = i+1 → diff (i+2) (H (i+1)) = A.D (i+1) - B.D (i+1) - coeff p i (H i)) := by
    intro j
    induction j with
    | zero => exact ⟨fun n => zero_mem _,fun i e => by omega⟩
    | succ j ih =>
      have hg := grade_sub (grade_sub (A.graded (j+1)) (B.graded (j+1))) (coeff_grade j ih.1)
      have hc : diff (j+1) (A.D (j+1) - B.D (j+1) - coeff p j (H j)) = 0 := by
        rw [diff_sub,diff_sub,A.higher,B.higher,diff_coeff]
        cases j with
        | zero => rw [h0,coeff_sub,sub_self]
        | succ j => rw [ih.2 j rfl,coeff_sub,coeff_sub,coeff_sq _ (show homogeneous p (j+1) (H j) from
              by cases j with
                 | zero => exact fun _ => zero_mem _
                 | succ j =>
                   change homogeneous p (j+2) (primitive p (j+1) _)
                   unfold primitive
                   split
                   · rename_i h
                     exact h.choose_spec.1
                   · exact fun _ => zero_mem _),sub_zero,sub_self]
      have he := primitive_spec hg hc (by omega)
      exact ⟨he.1,fun i e => by cases Nat.succ.inj e; exact he.2⟩
  exact ⟨H,fun j => (h j).1,h0,fun j => (h (j+1)).2 j rfl⟩

abbrev Split := P202Specs.AlexanderWhitney.Diagonal
attribute [local instance 2000] P202Specs.AlexanderWhitney.instFintypeDiagonal

lemma split_zero {A : Type*} [AddCommMonoid A] (f : Split 0 → A) :
    ∑ i, f i = f ⟨(0,0),rfl⟩ := by
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ (⟨(0,0),rfl⟩ : Split 0))]
  rintro ⟨⟨a,b⟩,h⟩ _ ne
  exact (ne (Subtype.ext (Prod.ext (by dsimp at *; omega) (by dsimp at *; omega)))).elim

lemma aw_zero (k : ℕ) (s : Simplex X 0) :
    awIter X k 0 (gen s) = pureWord (List.replicate (k+1) (⟨0,s⟩ : Cell X)) := by
  induction k with
  | zero => rw [awIter,gen,extend_single]; rfl
  | succ k ih =>
    rw [awIter,split_zero,gen,RelativeLaws.cup_single]
    simp only [P202.AlexanderWhitney.interval_self,LinearMap.id_apply]
    change snoc ⟨0,s⟩ (awIter X k 0 (gen s)) = _
    rw [ih,snoc_pure,← List.replicate_succ']
    
lemma start_fixed (p : ℕ) : t _ (start.{w} p 0) = start p 0 := by
  let s : Simplex (Model.{w} 0) 0 := ULift.up (𝟙 _)
  change t _ (awIter _ (p-1) 0 (gen s)) = awIter _ (p-1) 0 (gen s)
  rw [aw_zero,List.replicate_succ,t_cons,snoc_pure]
  simp [← List.replicate_succ',List.replicate_succ]

lemma existence_of_chain (hc : ∀ p, diff 0 (start.{w} p) = 0) : OddDiagonalSpec.existence.{w} := by
  intro p hp _
  let D : ℕ → Family.{w} := Nat.rec (start p) fun r a => primitive p r (coeff p r a)
  have h : ∀ j, homogeneous p j (D j) ∧
      ∀ i, j = i+1 → diff (i+1) (D (i+1)) = coeff p i (D i) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
        refine ⟨?_,fun i e => by omega⟩
        intro n
        let s : Simplex (Model.{w} n) n := ULift.up (𝟙 _)
        have he := aw_piece (p-1) s
        rw [Nat.sub_add_cancel hp.pos] at he
        exact he
      | succ j =>
        have hg := coeff_grade j (ih j (by omega)).1
        have he : diff j (coeff p j (D j)) = 0 := by
          rw [diff_coeff]
          cases j with
          | zero => change coeff p 0 (diff 0 (start p)) = 0; rw [hc,coeff_zero]
          | succ j => rw [(ih (j+1) (by omega)).2 j rfl,coeff_sq _ (ih j (by omega)).1]
        have hz : j = 0 → coeff p j (D j) 0 = 0 := by
          rintro rfl
          exact sub_eq_zero.mpr (start_fixed p)
        have e := primitive_spec hg he hz
        exact ⟨e.1,fun i hi => by cases Nat.succ.inj hi; exact e.2⟩
  exact ⟨D,fun j => (h j).1,rfl,hc p,fun j => (h (j+1)).2 j rfl⟩

def leftSplit (n : ℕ) : Option (Split n) ≃ Split (n+1) where
  toFun
    | none => ⟨(0,n+1),by simp⟩
    | some i => ⟨(i.val.1+1,i.val.2),by have := i.property; omega⟩
  invFun
    | ⟨(0,_),_⟩ => none
    | ⟨(a+1,b),h⟩ => some ⟨(a,b),by dsimp at *; omega⟩
  left_inv := by rintro (_|⟨⟨a,b⟩,h⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨_|a,b⟩,h⟩
    · simp at h
      subst b
      rfl
    · rfl

def rightSplit (n : ℕ) : Option (Split n) ≃ Split (n+1) where
  toFun
    | none => ⟨(n+1,0),rfl⟩
    | some i => ⟨(i.val.1,i.val.2+1),by have := i.property; omega⟩
  invFun
    | ⟨(_,0),_⟩ => none
    | ⟨(a,b+1),h⟩ => some ⟨(a,b),by dsimp at *; omega⟩
  left_inv := by rintro (_|⟨⟨a,b⟩,h⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨a,_|b⟩,h⟩
    · dsimp at h
      subst a
      rfl
    · rfl

lemma d_snoc_piece {k m : ℕ} {z : Tensor X} (hz : z ∈ piece X k m) (a : Cell X) :
    dT X (snoc a z) = snoc a (dT X z) + (-1 : ℤ)^m • lastD a z := by
  refine piece_induction hz (P := fun v => dT X (snoc a v) =
    snoc a (dT X v) + (-1 : ℤ)^m • lastD a v) (by simp) ?_ ?_ ?_
  · intro l _ hd
    rw [d_snoc,hd]
  · intro u v hu hv
    simp only [map_add,smul_add,hu,hv]
    abel
  · intro r v hv
    simp only [map_zsmul,hv,smul_add]
    rw [smul_comm r]

def leftTerm (k : ℕ) (s : Simplex X n) (i : Split n) : Tensor X :=
  snoc ⟨i.val.2,interval s i.val.1 i.val.2 i.property.le⟩
    (dT X (awIter X k i.val.1 (gen (interval s 0 i.val.1 (by have := i.property; omega)))))

def rightTerm (k : ℕ) (s : Simplex X n) (i : Split n) : Tensor X :=
  (-1 : ℤ)^i.val.1 • lastD ⟨i.val.2,interval s i.val.1 i.val.2 i.property.le⟩
    (awIter X k i.val.1 (gen (interval s 0 i.val.1 (by have := i.property; omega))))

lemma d_aw (k : ℕ) (s : Simplex X n) :
    dT X (awIter X (k+1) n (gen s)) =
      (∑ i, leftTerm k s i) + ∑ i, rightTerm k s i := by
  rw [awIter,gen,LinearMap.sum_apply,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [RelativeLaws.cup_single]
  exact d_snoc_piece (aw_piece k (interval s 0 i.val.1 (by have := i.property; omega)))
    ⟨i.val.2,interval s i.val.1 i.val.2 i.property.le⟩

lemma d_aw_zero (k : ℕ) (s : Simplex X 0) : dT X (awIter X k 0 (gen s)) = 0 := by
  rw [aw_zero,d_pure]
  generalize k+1 = m
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ,boundaryWord,firstD,ih]

def AWChain (X : TopCat.{w}) (k : ℕ) : Prop :=
  ∀ n (z : Chains ℤ X (n+1)), dT X (awIter X k (n+1) z) = awIter X k n (bd X n z)

lemma aw_leibniz (law : ProductSpec.cupLeibniz.{w,w,w,w}) (k : ℕ) (hk : AWChain X k)
    (s : Simplex X (n+1)) (i : Split n) :
    leftTerm k s (leftSplit n (some i)) + rightTerm k s (rightSplit n (some i)) =
      cup (appendCell i.val.2) i.property (awIter X k i.val.1) LinearMap.id
        (bd X n (gen s)) := by
  obtain ⟨⟨a,b⟩,h⟩ := i
  change a + b = n at h
  subst n
  have e := DFunLike.congr_fun (law X (Tensor X) (Chains ℤ X b) (Tensor X) (appendCell b)
    a b (awIter X k a) LinearMap.id) (gen s)
  refine Eq.trans ?_ e.symm
  simp only [gen,LinearMap.add_apply,LinearMap.smul_apply,RelativeLaws.cup_single]
  change snoc ⟨b,interval s (a+1) b (by omega)⟩
    (dT X (awIter X k (a+1) (gen (interval s 0 (a+1) (by omega))))) + _ = _
  rw [hk a]
  rfl

lemma aw_chain (law : ProductSpec.cupLeibniz.{w,w,w,w}) (X : TopCat.{w}) (k : ℕ) :
    AWChain X k := by
  induction k with
  | zero =>
    intro n z
    suffices e : (dT X).comp (awIter X 0 (n+1)) = (awIter X 0 n).comp (bd X n) from
      DFunLike.congr_fun e z
    apply on_basis
    intro s
    simp only [LinearMap.comp_apply,awIter,extend_single,d_pure,boundaryWord,firstD,
      map_zero,smul_zero,add_zero]
    rfl
  | succ k ih =>
    intro n z
    suffices e : (dT X).comp (awIter X (k+1) (n+1)) = (awIter X (k+1) n).comp (bd X n) from
      DFunLike.congr_fun e z
    apply on_basis
    intro s
    change dT X (awIter X (k+1) (n+1) (gen s)) = awIter X (k+1) n (bd X n (gen s))
    have hl : leftTerm k s (leftSplit n none) = 0 := by
      change snoc _ (dT X (awIter X k 0 (gen (interval s 0 0 (by omega))))) = 0
      rw [d_aw_zero,map_zero]
    have hr : rightTerm k s (rightSplit n none) = 0 := by
      change (-1 : ℤ)^(n+1) • (0 : Tensor X) = 0
      rw [smul_zero]
    rw [d_aw,← Equiv.sum_comp (leftSplit n),← Equiv.sum_comp (rightSplit n),
      Fintype.sum_option,Fintype.sum_option,hl,hr,zero_add,zero_add,← Finset.sum_add_distrib,
      awIter,LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => aw_leibniz law k ih s i)

lemma start_chain (law : ProductSpec.cupLeibniz.{w,w,w,w}) (p : ℕ) :
    diff 0 (start.{w} p) = 0 := by
  funext n
  cases n with
  | zero => exact d_aw_zero (p-1) (P202.CupProduct.DiagonalModels.universal 0)
  | succ n =>
    let X := Model.{w} (n+1)
    let s : Simplex X (n+1) := ULift.up (𝟙 _)
    have e := value_diff (start p) 0 s
    rw [realize_start,pow_zero,one_smul] at e
    have h : value (diff 0 (start p)) s = 0 := by
      refine e.trans (sub_eq_zero.mpr ?_)
      change dT X (push (𝟙 X) (awIter X (p-1) (n+1) (gen s))) = _
      rw [push_id]
      exact aw_chain law X (p-1) n (gen s)
    exact (push_id _).symm.trans h

lemma value_grade (hx : homogeneous p r x) (s : Simplex X n) :
    value x s ∈ piece X p (n+r) := push_piece _ (hx n)

lemma value_higher_zero (A : Diagonal.{w} p) (r : ℕ) (s : Simplex X 0) :
    dT X (value (A.D (r+1)) s) = step p r (t X) (value (A.D r) s) := by
  let f : Model 0 ⟶ X := s.down
  exact (push_d f _).symm.trans ((congrArg (push f) (congrFun (A.higher r) 0)).trans
    (Cyclic.step_map p r _ _ (push f) (push_t f) _))

lemma d_squared (v : Tensor X) : dT X (dT X v) = 0 := by
  suffices e : (dT X).comp (dT X) = 0 from DFunLike.congr_fun e v
  apply on_basis
  intro l
  change dT X (dT X (pureWord l)) = 0
  induction l with
  | nil => simp [boundaryWord]
  | cons a l ih =>
    rw [← prepend_pure]
    obtain ⟨_|m,s⟩ := a
    · rw [d_vertex,d_vertex,ih,map_zero]
    · rw [← front_gen,d_front,map_add,map_zsmul,d_front,ih,map_zero,smul_zero,add_zero]
      cases m with
      | zero =>
        have h : bd X 0 (gen s) = gen (face 0 s) - gen (face 1 s) :=
          (P202.SingularChains.boundary_single ℤ ℤ X 0 s 1).trans
            (by simp [gen,Fin.sum_univ_two,sub_eq_add_neg])
        rw [h,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,
          front_gen,front_gen,front_gen,front_gen,d_vertex,d_vertex,pow_one,neg_one_zsmul]
        abel
      | succ m =>
        have h : bd X m (bd X (m+1) (gen s)) = 0 :=
          DFunLike.congr_fun (P202.SingularChains.boundary_squared ℤ ℤ X m) (gen s)
        rw [d_front,h,map_zero,LinearMap.zero_apply,zero_add,pow_succ _ (m+1),
          mul_neg_one,neg_smul,add_neg_cancel]

theorem existence : OddDiagonalSpec.existence.{w} :=
  existence_of_chain (start_chain OrdinaryProducts.cupLeibniz)

end IndexGeometry.TOP05.OddDiagonal
