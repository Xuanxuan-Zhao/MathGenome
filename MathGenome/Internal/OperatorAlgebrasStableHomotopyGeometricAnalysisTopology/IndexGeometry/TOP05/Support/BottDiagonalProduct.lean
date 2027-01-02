import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottDiagonalMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottBlockSigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuLevelSigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottDiagonalProduct

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.BottDiagonalProduct
open BottDiagonalMapSpec BottDiagonalProductSpec
variable {M : Model} {c : Coordinates M}

def Ranges (M : Model) (c : Coordinates M) : Prop :=
  ∀ d, Function.Injective (c d) ∧ ∀ z, z ∈ Set.range (c d) ↔ Even d ∨ z = 0

lemma heq_coeff (hc : Ranges M c) {d e : ℤ} (h : d = e) {x : G M d} {y : G M e}
    (H : c d x = c e y) : HEq x y := by
  subst e
  exact heq_of_eq ((hc d).1 H)

lemma coefficient (hc : Ranges M c) (d : ℤ) (x : G M d) :
    Even d ∨ c d x = 0 := ((hc d).2 _).mp ⟨x,rfl⟩

lemma product_exists (hc : Ranges M c) :
    ∃ mul : Product M, ∀ d e x y, c _ (mul d e x y) = c d x * c e y := by
  have H (d e : ℤ) (x : G M d) (y : G M e) : c d x * c e y ∈ Set.range (c (d+e)) := by
    rw [(hc _).2]
    rcases coefficient hc d x with hd|hd
    · rcases coefficient hc e y with he|he
      · exact .inl (hd.add he)
      · exact .inr (by rw [he,mul_zero])
    · exact .inr (by rw [hd,zero_mul])
  exact ⟨fun d e x y => (H d e x y).choose,fun d e x y => (H d e x y).choose_spec⟩

variable {mul : Product M}

lemma periodic (hc : Ranges M c)
    (hm : ∀ d e x y, c _ (mul d e x y) = c d x * c e y)
    {e : ℤ} (he : Even e) (u : G M e) (hu : c e u = M.ε) (d : ℤ) :
    Function.Bijective (mul e d u) := by
  constructor
  · intro x y h
    have H := congrArg (c (e+d)) h
    rw [hm,hm,hu] at H
    apply (hc d).1
    rcases M.sign with hs|hs <;> simpa [hs] using H
  · intro y
    have H : M.ε * c (e+d) y ∈ Set.range (c d) := by
      rw [(hc d).2]
      rcases coefficient hc _ y with h|h
      · exact .inl (by simpa using h.sub he)
      exact .inr (by rw [h,mul_zero])
    obtain ⟨x,hx⟩ := H
    refine ⟨x,(hc _).1 ?_⟩
    rw [hm,hu,hx]
    rcases M.sign with hs|hs <;> simp [hs]

lemma laws (hc : Ranges M c)
    (hm : ∀ d e x y, c _ (mul d e x y) = c d x * c e y) : Laws M c mul := by
  refine ⟨hm,?_,?_,?_,?_,?_⟩
  · intro d e x y z
    apply (hc _).1
    simp only [hm,map_add,add_mul]
  · intro d e x y z
    apply (hc _).1
    simp only [hm,map_add,mul_add]
  · intro d e f x y z
    apply heq_coeff hc (add_assoc d e f)
    simp only [hm,mul_assoc]
  · intro d e x y
    apply heq_coeff hc (add_comm d e)
    rw [hm,map_zsmul,hm,smul_eq_mul]
    rcases coefficient hc d x with h|h
    · rw [(h.mul_right e).natAbs.neg_one_pow,one_mul,mul_comm]
    · simp [h]
  have hp : Even (2 : ℤ) := ⟨1,rfl⟩
  obtain ⟨one,ho⟩ := ((hc 0).2 1).mpr (.inl Even.zero)
  obtain ⟨u,hu⟩ := ((hc 2).2 M.ε).mpr (.inl hp)
  obtain ⟨v,hv⟩ := ((hc (-2)).2 M.ε).mpr (.inl hp.neg)
  refine ⟨one,u,v,ho,hu,hv,?_,?_,?_,fun d =>
    ⟨periodic hc hm hp u hu d,periodic hc hm hp.neg v hv d⟩⟩
  · intro d x
    exact ⟨heq_coeff hc (zero_add d) (by rw [hm,ho,one_mul]),
      heq_coeff hc (add_zero d) (by rw [hm,ho,mul_one])⟩
  · apply heq_coeff hc (by decide)
    rw [hm,hu,hv,ho]
    rcases M.sign with h|h <;> rw [h] <;> decide
  · apply heq_coeff hc (by decide)
    rw [hm,hu,hv,ho]
    rcases M.sign with h|h <;> rw [h] <;> decide

open OrthogonalSpec ConfigurationSpec ConnectiveSpec
set_option maxHeartbeats 800000

abbrev Hpi (X : Seq.{0}) (k n : ℕ) := Additive (Spaces.pi (n+2) (X.obj.stage k))
abbrev qcl {X : Seq.{0}} {k n : ℕ} (a : CubeAt X k n) : Hpi X k n :=
  Additive.ofMul (Quotient.mk' a)

lemma q_cast {X : Seq.{0}} {k n i j : ℕ} (a : k = i) (b : n = j) (x : CubeAt X k n) :
    HEq (qcl x) (qcl (X := X) (k := i) (n := j)
      (cast (congrArg₂ (fun s t => ↥(CubeAt X s t)) a b) x)) := by
  subst i j; rfl

lemma incl_eq (X : Seq.{0}) (d : ℤ) {i j : ℕ} {x : (stablePiDiagram X.obj d).obj i}
    {y : (stablePiDiagram X.obj d).obj j} (h : i = j) (e : HEq x y) :
    colimit.ι (stablePiDiagram X.obj d) i x = colimit.ι (stablePiDiagram X.obj d) j y := by
  subst j; rw [eq_of_heq e]

open private at_tail step from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuLevelSigns

def up {X : Seq.{0}} {k n : ℕ} (x : CubeAt X k n) : CubeAt X (k+1) (n+1) :=
  mapLoop (X.obj.structureMap k) (suspendLoop x)

lemma cls_step (X : Seq.{0}) (d : ℤ) {k n : ℕ} (h : d + k = n + (2 : ℤ))
    (x : CubeAt X k n) :
    cls X d (by omega) (up x) = cls X d h x :=
  step X d h x

lemma stage_iso (M : Model) (d : ℤ) {k n : ℕ} (h : d + k = n + (2 : ℤ)) (hk : 0 < k) :
    ∃ e : Hpi M.Z k n ≃+ G M d, ∀ x : CubeAt M.Z k n, e (qcl x) = cls M.Z d h x := by
  obtain ⟨i,rfl,rfl⟩ : ∃ i, k = tailStart d+i ∧ n = excessDegree d+i :=
    ⟨k-tailStart d,by unfold tailStart; omega,by unfold excessDegree tailStart; omega⟩
  have := M.inclusions d i hk
  exact ⟨(asIso (colimit.ι (stablePiDiagram M.Z.obj d) i)).addCommGroupIsoToAddEquiv,
    fun x => (at_tail M.Z d i x).symm⟩

lemma raw_iso (M : Model) (k n : ℕ) (hk : 0 < k) :
    ∃ e : Hpi M.Z k n ≃+ PiK M.a M.v (n+k+2 : ℕ),
      ∀ x : CubeAt M.Z k n, M.c _ (e (qcl x)) = raw M x := by
  let b := (piMap (backChart M k) n).toAdditive
  let f : BasedMap (CentralSpec.topLevel (CentralSpec.model M.a M.v) k) (M.Z.obj.stage k) :=
    ⟨⟨_,(M.chart k).continuous⟩,M.pt k⟩
  let a := (piMap f n).toAdditive
  have hb : Function.Bijective b := by
    have L : Function.LeftInverse a b := by
      intro z
      induction z using Quotient.inductionOn with
      | _ x => exact congrArg Quotient.mk' (GenLoop.ext _ _ fun t => (M.chart k).apply_symm_apply (x t))
    have R : Function.RightInverse a b := by
      intro z
      induction z using Quotient.inductionOn with
      | _ x => exact congrArg Quotient.mk' (GenLoop.ext _ _ fun t => (M.chart k).symm_apply_apply (x t))
    exact ⟨L.injective,R.surjective⟩
  obtain ⟨e,he⟩ := (M.computes k hk).2.2 n
  refine ⟨(AddEquiv.ofBijective b hb).trans e,?_⟩
  intro x
  obtain ⟨y,hy,ey⟩ := he (mapLoop (backChart M k) x)
  apply congrArg (M.c (n+k+2))
  refine ey.symm.trans ?_
  let d : ℤ := (n+k+2 : ℕ)
  have ht : tailStart d = 0 := by unfold d tailStart; omega
  have hn : excessDegree d + (k+k) = n+k*3 := by unfold d excessDegree; omega
  unfold cls
  dsimp only
  let i := k+k-tailStart d
  apply incl_eq (spectrum M.a M.v) d (by unfold tailStart; omega)
  exact hy.symm.trans (q_cast (X := spectrum M.a M.v) (k := k+k) (n := n+k*3)
    (i := tailStart d+i) (j := excessDegree d+i) (by unfold i; omega) (by unfold i; omega) _)

def weight (M : Model) (k : ℕ) := (-M.ε)^k
lemma weight_sq (M : Model) (k : ℕ) : weight M k * weight M k = 1 := by
  unfold weight
  rw [← mul_pow,neg_mul_neg,show M.ε * M.ε = 1 by
    rcases M.sign with h|h <;> rw [h] <;> decide,one_pow]

def StepFormula (M : Model) : Prop :=
  ∀ k n (x : CubeAt M.Z k n), raw M (up x) = -M.ε * raw M x

lemma at_level (M : Model) (d : ℤ) {k n : ℕ} (h : d + k = n + (2 : ℤ)) (hk : 0 < k) :
    ∃ f : G M d →+ ℤ, Function.Injective f ∧ (∀ z, z ∈ Set.range f ↔ Even d ∨ z = 0) ∧
      ∀ x : CubeAt M.Z k n, f (cls M.Z d h x) = weight M k * raw M x := by
  obtain ⟨u,hu⟩ := stage_iso M d h hk
  obtain ⟨v,hv⟩ := raw_iso M k n hk
  let e := u.symm.trans v
  let a := M.c (n+k+2)
  let f := weight M k • (a.comp e.toAddMonoidHom)
  have H (x : G M d) : f x = weight M k * a (e x) := by
    simp only [f,AddMonoidHom.smul_apply,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,smul_eq_mul]
  have W (z : ℤ) : weight M k * (weight M k * z) = z := by rw [← mul_assoc,weight_sq,one_mul]
  have ha := M.coeff (n+k+2)
  refine ⟨f,?_,?_,?_⟩
  · intro x y eq
    apply e.injective
    apply ha.1
    rw [H,H] at eq
    exact (W _).symm.trans ((congrArg (weight M k * ·) eq).trans (W _))
  · intro z
    have ev : Even d ↔ Even (n+k+2) := by rw [Int.even_iff,Nat.even_iff]; omega
    rw [ev]
    constructor
    · rintro ⟨x,rfl⟩
      rcases (ha.2 (a (e x))).mp ⟨_,rfl⟩ with h|h
      · exact .inl h
      exact .inr (by rw [H,h,mul_zero])
    · intro hz
      obtain ⟨y,hy⟩ := (ha.2 (weight M k * z)).mpr (hz.imp_right fun h => by rw [h,mul_zero])
      refine ⟨e.symm y,?_⟩
      rw [H,e.apply_symm_apply,hy,W]
  · intro x
    rw [H,← hu]
    change weight M k * a (v (u.symm (u (qcl x)))) = _
    rw [u.symm_apply_apply,hv]

lemma descend (hs : StepFormula M) :
    ∃ c : Coordinates M, Ranges M c ∧ Fractions M c := by
  have H (d : ℤ) := at_level M d (k := tailStart d+1) (n := excessDegree d+1)
    (by have := tail_degree d 1; omega) (by omega)
  choose c hc hr he using H
  refine ⟨c,fun d => ⟨hc d,hr d⟩,?_⟩
  intro d k n h x
  obtain ⟨i,rfl,rfl⟩ : ∃ i, k = tailStart d+i ∧ n = excessDegree d+i :=
    ⟨k-tailStart d,by unfold tailStart; omega,by unfold excessDegree tailStart; omega⟩
  have step (k n : ℕ) (x : CubeAt M.Z k n) :
      weight M (k+1) * raw M (up x) = weight M k * raw M x := by
    rw [hs]
    unfold weight
    have t : -M.ε * -M.ε = 1 := by simpa [weight] using weight_sq M 1
    rw [pow_succ,mul_assoc,← mul_assoc (-M.ε),t,one_mul]
  cases i with
  | zero =>
    rw [← cls_step M.Z d h x,he d (up x),step]
    rfl
  | succ i =>
    induction i with
    | zero => exact he d x
    | succ i ih =>
      let k := tailStart d + (i+1)
      let n := excessDegree d + (i+1)
      have hd : d + k = n + (2 : ℤ) := by unfold k n; omega
      have ht := (M.transitions k n (by unfold k; omega)).2 (Quotient.mk' x)
      obtain ⟨y,hy⟩ := ht
      induction y using Quotient.inductionOn with
      | _ y =>
        have e : qcl (up (X := M.Z) (k := k) (n := n) y) = qcl x := hy
        obtain ⟨a,ha⟩ := stage_iso M d h (by omega)
        obtain ⟨b,hb⟩ := raw_iso M _ (excessDegree d + (i+1+1)) (show 0 < tailStart d + (i+1+1) by omega)
        rw [← ha,← e,ha,cls_step M.Z d hd,ih hd y]
        change weight M k * raw M y = weight M (k+1) * raw M x
        rw [← step k n y,← hb,← hb,e]

lemma cls_natural {X Y : Seq.{0}} (f : X ⟶ Y) (d : ℤ) {k n : ℕ}
    (h : d + k = n + (2 : ℤ)) (x : CubeAt X k n) :
    (P d).map f (cls X d h x) = cls Y d h (mapLoop (f.hom.level k) x) := by
  obtain ⟨i,rfl,rfl⟩ : ∃ i, k = tailStart d+i ∧ n = excessDegree d+i :=
    ⟨k-tailStart d,by unfold tailStart; omega,by unfold excessDegree tailStart; omega⟩
  rw [at_tail,at_tail]
  exact ConcreteCategory.congr_hom (ι_colimMap (stablePiNatTrans f.hom d) i) (qcl x)

def RawPair (M : Model) : Prop :=
  ∃ p : Pair M, Realizes M p ∧
  ∀ i j n m (x : CubeAt M.Z i n) (y : CubeAt M.Z j m),
    ∃ z : CubeAt M.Z (i+j) (n+2+m), Paired M p x y z ∧
      raw M z = (-1 : ℤ)^(i*j) * (raw M x * raw M y)

lemma induced (hc : Ranges M c) (hf : Fractions M c) (hp : RawPair M)
    (hm : ∀ d e x y, c _ (mul d e x y) = c d x * c e y) : Induced M mul := by
  obtain ⟨p,hp,hr⟩ := hp
  refine ⟨p,hp,?_⟩
  intro d e i j n m h l x y
  obtain ⟨z,hz,he⟩ := hr i j n m x y
  refine ⟨z,hz,(hc _).1 ?_⟩
  rw [hm,map_zsmul,smul_eq_mul,hf,hf,hf,he,pow_add]
  have s : ((-1 : ℤ)^(i*j))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; simp
  linear_combination -((-M.ε)^i * (-M.ε)^j * raw M x * raw M y) * s

open KTheoryFoundations.Topology
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

open Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
open CentralSpec PermutationSpec
open private productInverse productInverse_projection productInverse_continuous
  realizationChart_naturality realizationChart_map realizationChart_zero from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

abbrev lev (M : Model) := diagonalLevel (model M.a M.v)

def simPair (M : Model) (i j : ℕ) :
    (lev M i).obj ⊗ (lev M j).obj ⟶ (lev M (i+j)).obj where
  app _ := TypeCat.ofHom fun a => M.L.mul a.1 a.2
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro a
    exact (M.laws.mulNat f a.1 a.2).symm

def pair (M : Model) : Pair M := fun i j x y =>
  M.chart (i+j) (realization.map (simPair M i j)
    (productInverse (X := (lev M i).obj) (Y := (lev M j).obj)
      ((M.chart i).symm x,(M.chart j).symm y)))

lemma realizes_pair (M : Model) : Realizes M (pair M) := by
  intro i j q y z t
  unfold pair
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  have h := productInverse_projection (lev M i).obj (lev M j).obj
    (realizationChart (X := (lev M i).obj ⊗ (lev M j).obj) (y,z) t)
  change productInverse (realization.map (fst _ _) _,realization.map (snd _ _) _) = _ at h
  erw [realizationChart_naturality,realizationChart_naturality] at h
  erw [h,realizationChart_naturality]
  rfl

lemma pt_chart (M : Model) (i : ℕ) (q : Deg) (t : PermutationSpec.D q) :
    M.chart i (realizationChart ((lev M i).pt q) t) = (M.Z.obj.stage i).point := by
  let f := SimplexCategory.const q.unop ⦋0⦌ 0
  rw [← (lev M i).nat f.op,realizationChart_map,realizationChart_zero]
  exact M.pt i

lemma pair_left (M : Model) (i j : ℕ) (z : M.Z.obj.stage j) :
    pair M i j (M.Z.obj.stage i).point z = (M.Z.obj.stage (i+j)).point := by
  obtain ⟨m,a,⟨t⟩,ha⟩ := exists_simplexMap_eq (lev M j).obj ((M.chart j).symm z)
  have h : M.chart j (realizationChart a t) = z := (M.chart j).eq_symm_apply.mp ha
  rw [← h,← pt_chart M i (op m) t,realizes_pair]
  erw [M.laws.left]
  exact pt_chart M _ _ _

lemma pair_right (M : Model) (i j : ℕ) (z : M.Z.obj.stage i) :
    pair M i j z (M.Z.obj.stage j).point = (M.Z.obj.stage (i+j)).point := by
  obtain ⟨m,a,⟨t⟩,ha⟩ := exists_simplexMap_eq (lev M i).obj ((M.chart i).symm z)
  have h : M.chart i (realizationChart a t) = z := (M.chart i).eq_symm_apply.mp ha
  rw [← h,← pt_chart M j (op m) t,realizes_pair]
  erw [M.laws.right]
  exact pt_chart M _ _ _

open private continuous_to_kification from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
lemma pair_cube (M : Model) {i j n m : ℕ} (x : CubeAt M.Z i n) (y : CubeAt M.Z j m) :
    ∃ z : CubeAt M.Z (i+j) (n+2+m), Paired M (pair M) x y z := by
  let T := Fin ((n+2)+(m+2)) → I
  let l := fun w : T => fun r : Fin (n+2) => w (Fin.castAdd (m+2) r)
  let r := fun w : T => fun s : Fin (m+2) => w (Fin.natAdd (n+2) s)
  refine ⟨⟨⟨fun w => pair M i j (x (l w)) (y (r w)),?_⟩,?_⟩,?_⟩
  · let F : C(T,realization.obj (lev M i).obj × realization.obj (lev M j).obj) :=
      ⟨_,((M.chart i).symm.continuous.comp (x.val.continuous.comp
        (show Continuous l by unfold l; fun_prop))).prodMk
          ((M.chart j).symm.continuous.comp (y.val.continuous.comp
            (show Continuous r by unfold r; fun_prop)))⟩
    exact (M.chart (i+j)).continuous.comp ((realization.map (simPair M i j)).hom.continuous.comp
      (productInverse_continuous.comp (continuous_to_kification (K := CompHaus.of T) F)))
  · intro w hw
    change pair M i j (x (l w)) (y (r w)) = _
    obtain ⟨s,hs⟩ := hw
    change Fin ((n+2)+(m+2)) at s
    cases s using Fin.addCases with
    | left s => rw [GenLoop.boundary x _ ⟨s,hs⟩]; exact pair_left M _ _ _
    | right s => rw [GenLoop.boundary y _ ⟨s,hs⟩]; exact pair_right M _ _ _
  · intro s t
    change pair M i j (x (l (Fin.append s t))) (y (r (Fin.append s t))) = _
    simp [l,r]

open BottBlockSignsSpec (evalBlock PairSign StepSign LocSign)

lemma eval_pair (M : Model) (i j : ℕ) (x : M.Z.obj.stage i) (y : M.Z.obj.stage j) :
    evalBlock M (i+j) (pair M i j x y) =
      combine M.m (evalBlock M i x) (evalBlock M j y) := by
  obtain ⟨e,he⟩ := realizationProduct (lev M i).obj (lev M j).obj
  let z := e.inv ((M.chart i).symm x,(M.chart j).symm y)
  have h := he z
  unfold z at h
  erw [← TopCat.comp_app,e.inv_hom_id] at h
  change ((M.chart i).symm x,(M.chart j).symm y) =
    (realization.map (fst _ _) z,realization.map (snd _ _) z) at h
  obtain ⟨m,⟨a,b⟩,⟨t⟩,hz⟩ := exists_simplexMap_eq _ z
  change realizationChart (X := (lev M i).obj ⊗ (lev M j).obj) (a,b) t = z at hz
  erw [← hz,realizationChart_naturality,realizationChart_naturality] at h
  have hx : M.chart i (realizationChart a t) = x :=
    (M.chart i).eq_symm_apply.mp (congrArg Prod.fst h).symm
  have hy : M.chart j (realizationChart b t) = y :=
    (M.chart j).eq_symm_apply.mp (congrArg Prod.snd h).symm
  rw [← hx,← hy,realizes_pair]
  have eback (k) (v : topLevel (model M.a M.v) k) : backChart M k (M.chart k v) = v :=
    (M.chart k).symm_apply_apply _
  unfold evalBlock
  erw [eback,eback,eback]
  exact M.formula.1 i j _ a b t

lemma eval_step (M : Model) (k : ℕ) (z : M.Z.obj.stage k) (s : I) :
    evalBlock M (k+1) (M.Z.obj.structureMap k (suspMk _ s z)) =
      rotatePoint (finRotate (k+1)) (combine M.m (evalBlock M k z)
        (insertPoint M.m (fun t => M.f t) (M.a (circle 0 s) M.m.one))) := by
  obtain ⟨i,y,⟨t⟩,hy⟩ := exists_simplexMap_eq (lev M k).obj ((M.chart k).symm z)
  obtain ⟨q,f,e,u,he⟩ := PermutationRestriction.prismCover (p := op i) (t,s)
  let a := (lev M k).obj.map f y
  have eq : M.chart k (realizationChart a u) = z := (M.chart k).eq_symm_apply.mp
    ((realizationChart_map f.unop y u).trans
      ((congrArg (realizationChart y) (congrArg Prod.fst he)).trans hy))
  have et : time e u = s := congrArg Prod.snd he
  rw [← eq,← et]
  have E : M.Z.obj.structureMap k (suspMk _ (time e u) (M.chart k (realizationChart a u))) =
      M.chart (k+1) (realizationChart (X := (lev M (k+1)).obj) (advance M.L a e) u) :=
    M.step k q a u e
  rw [E]
  have eback (k) (v : topLevel (model M.a M.v) k) : backChart M k (M.chart k v) = v :=
    (M.chart k).symm_apply_apply _
  unfold evalBlock
  erw [eback,eback]
  exact M.formula.2.2.2 k q a e u

lemma raw_pair (H : PairSign M) : RawPair M := by
  refine ⟨pair M,realizes_pair M,?_⟩
  intro i j n m x y
  obtain ⟨z,hz⟩ := pair_cube M x y
  refine ⟨z,hz,H i j n m x y z ?_⟩
  intro s t
  rw [hz,eval_pair]

lemma raw_step (H : StepSign M) : StepFormula M := by
  intro k n x
  apply H k n x (up x)
  intro v s
  change evalBlock M (k+1)
    (M.Z.obj.structureMap k (suspMk _ ((Fin.snoc v s : Fin (n+2+1) → I) (Fin.last _))
      (x (Fin.init (Fin.snoc v s : Fin (n+2+1) → I))))) = _
  rw [Fin.snoc_last,Fin.init_snoc,eval_step]

def RawLoc (M : Model) : Prop :=
  ∀ n (x : CubeAt M.Y 2 n), raw M (mapLoop (M.j.hom.level 2) x) =
    M.c n (cls (spectrum M.a M.v) n (k := 2) (n := n) (by omega)
      (mapLoop (BottDiagonalMap.evalLevel M 2) x))

lemma normalized (hc : Ranges M c) (hf : Fractions M c) (hl : RawLoc M)
    (hm : MapCalculation M) : Normalized M c := by
  obtain ⟨h,he,hh,_,hj⟩ := hm
  refine ⟨hc,h,he,hh,?_⟩
  intro n y
  have ht : (n : ℤ) + (2 : ℕ) = n + (2 : ℤ) := by omega
  obtain ⟨a,ha⟩ := stage_iso M n (k := 2) (n := n) ht (by decide)
  obtain ⟨b,hb⟩ := a.surjective ((P n).map M.j y)
  obtain ⟨r,hr⟩ := (BottDiagonalMap.level_bij M (BottDiagonalMap.perfect M) n).2 b
  induction r using Quotient.inductionOn with
  | _ x =>
    have eq : cls M.Y n ht x = y := by
      apply ((ConcreteCategory.isIso_iff_bijective _).mp (hj n).1).1
      rw [cls_natural,← ha,← hb,← hr]
      rfl
    have ev : mapLoop (h.hom.level 2) x = mapLoop (BottDiagonalMap.evalLevel M 2) x := by
      apply GenLoop.ext
      intro s
      change h.hom.level 2 (x s) = BottDiagonalMap.evalLevel M 2 (x s)
      obtain ⟨q,z,t,_,hz,_⟩ := BottDiagonalMap.cover M 2 (x s) 0
      rw [← hz,he,BottDiagonalMap.eval_chart]
    rw [← eq,cls_natural,cls_natural,hf,hl,ev]
    have w : (-M.ε)^2 = 1 := by rcases M.sign with e|e <;> rw [e] <;> decide
    rw [w,one_mul]

theorem assemble (hm : MapCalculation M) (hs : StepFormula M) (hl : RawLoc M)
    (hp : RawPair M) : RingCalculation M := by
  obtain ⟨c,hc,hf⟩ := descend hs
  obtain ⟨m,h⟩ := product_exists hc
  exact ⟨c,m,normalized hc hf hl hm,hf,induced hc hf hp h,laws hc h⟩

lemma raw_loc (H : LocSign M) : RawLoc M := by
  intro n x
  apply H
  intro v
  exact BottDiagonalMap.loc_eval M (x v)

/-- The realized diagonal has Laurent coefficients in the original Bott coordinate.
The block signs account for the reversed loop arguments in the stage fractions. -/
theorem calculation : BottDiagonalProductSpec.calculation := by
  intro M hm
  obtain ⟨hs,hl,hp⟩ := BottBlockSigns.signs M
  exact assemble hm (raw_step hs) (raw_loc hl) (raw_pair hp)

/-- The induced localization map with the realized singular model identified
with the original connective spectrum by evaluation. -/
def localizationMap (M : Model) (n : ℕ) : PiK M.a M.v n →+ G M n := by
  have hi : IsIso ((P n).map (BottDiagonalMap.comparison M)) :=
    JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
      (BottDiagonalMap.comparison M).hom (BottDiagonalMap.eval_weak M) n
  exact (inv ((P n).map (BottDiagonalMap.comparison M)) ≫ (P n).map M.j).hom

lemma localization_coeff (hc : Normalized M c) (n : ℕ) (x : PiK M.a M.v n) :
    c n (localizationMap M n x) = M.c n x := by
  obtain ⟨h,he,hi,hc⟩ := hc.2
  have e : h = BottDiagonalMap.comparison M := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro k z
    obtain ⟨q,y,t,_,rfl,_⟩ := BottDiagonalMap.cover M k z 0
    exact (he k q y t).trans (BottDiagonalMap.eval_chart M k q y t).symm
  subst h
  let u := (P n).map (BottDiagonalMap.comparison M)
  have hu : IsIso u := hi n
  change c n ((P n).map M.j (inv u x)) = _
  rw [hc]
  change M.c n ((inv u ≫ u) x) = _
  rw [IsIso.inv_hom_id]
  rfl

/-- On connective representatives the product after localization is the
image of their tensor product, with the level arguments in reverse order. -/
lemma localization_product (hc : Normalized M c) (hl : Laws M c mul)
    {i j : ℕ} {x : PiK M.a M.v i} {y : PiK M.a M.v j} {g : Rep i} {k : Rep j}
    (hx : Lift M.a M.v i g x) (hy : Lift M.a M.v j k y) :
    ∃ (b : CubicalLoop (i+j+2) (level 2)) (z : PiK M.a M.v (i+j : ℕ)),
      Stage M.a M.v (i+j) b z ∧
      HEq (mul i j (localizationMap M i x) (localizationMap M j y))
        (localizationMap M (i+j) z) ∧
      ∀ w : Fin (i+j) → I, ∀ s t : I,
        b (Fin.snoc (Fin.snoc w t) s) = M.m.pair 1 1
          (g (Fin.snoc (fun r => w (Fin.castAdd j r)) s))
          (k (Fin.snoc (fun r => w (Fin.natAdd i r)) t)) := by
  obtain ⟨b,z,hz,hm,hb⟩ := M.product i j g k x y hx hy
  refine ⟨b,z,hz,heq_coeff hc.1 (Int.natCast_add i j).symm ?_,hb⟩
  rw [hl.1,localization_coeff hc,localization_coeff hc,localization_coeff hc,hm]

lemma signed_coeff (hc : Normalized M c) :
    c 2 (localizationMap M 2 (M.ε • M.u)) = M.ε := by
  refine (localization_coeff hc 2 (M.ε • M.u)).trans ?_
  rw [map_zsmul,M.norm,smul_eq_mul,mul_one]

/-- Identify the element acting invertibly in the ring laws with the actual
image of the signed Bott generator. Its inverse has the same coefficient. -/
lemma signed_image (hc : Normalized M c) (hl : Laws M c mul) :
    let u := localizationMap M 2 (M.ε • M.u)
    ∃ (one : G M 0) (v : G M (-2)), c 0 one = 1 ∧ c (-2) v = M.ε ∧
      HEq (mul 2 (-2) u v) one ∧ HEq (mul (-2) 2 v u) one ∧
      ∀ d, Function.Bijective (mul 2 d u) ∧ Function.Bijective (mul (-2) d v) := by
  obtain ⟨_,_,_,_,_,one,u,v,h1,hu,hv,_,huv,hvu,hbij⟩ := hl
  have e : localizationMap M 2 (M.ε • M.u) = u := by
    apply (hc.1 2).1
    rw [signed_coeff hc,hu]
  dsimp only
  rw [e]
  exact ⟨one,v,h1,hv,huv,hvu,hbij⟩

/-- Inverse powers for the telescope. Multiplication by the localized signed
class cancels one power, and the coefficient of a shifted localization is
measured in the original positive Bott coordinate. -/
lemma inverse_powers (hc : Normalized M c) (hl : Laws M c mul) :
    ∃ v : ∀ i : ℕ, G M (-2 * (i : ℤ)),
      (∀ i, c _ (v i) = M.ε ^ i) ∧
      (∀ i, HEq (mul 2 _ (localizationMap M 2 (M.ε • M.u)) (v (i+1))) (v i)) ∧
      ∀ (i n : ℕ) (x : PiK M.a M.v n),
        c _ (mul _ n (v i) (localizationMap M n x)) = M.ε ^ i * M.c n x := by
  have existsPow (i : ℕ) : M.ε ^ i ∈ Set.range (c (-2 * (i : ℤ))) :=
    ((hc.1 _).2 _).mpr (.inl ((show Even (-2 : ℤ) from ⟨-1,rfl⟩).mul_right _))
  let v := fun i => (existsPow i).choose
  have hv (i : ℕ) : c _ (v i) = M.ε ^ i := (existsPow i).choose_spec
  refine ⟨v,hv,?_,?_⟩
  · intro i
    apply heq_coeff hc.1 (by omega)
    rw [hl.1,signed_coeff hc,hv,hv,pow_succ',← mul_assoc]
    rw [show M.ε * M.ε = 1 by rcases M.sign with h|h <;> rw [h] <;> decide,one_mul]
  · intro i n x
    rw [hl.1,hv,localization_coeff hc]

end IndexGeometry.TOP05.BottDiagonalProduct
