import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealLaurent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGluingCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FamilyLoops

noncomputable section
namespace IndexGeometry.TOP05.RealLaurent
open RealSpec RealGluingSpec RealPencilSpec RealGluing unitInterval
open FamilyLoops.Laurent
open scoped ComplexConjugate
universe u
variable {X : Type u} [TopologicalSpace X] {t : Action X} {E : RealBundle t} {N : ℕ}
set_option maxHeartbeats 800000

abbrev Mat (n : ℕ) := Vec n →L[ℂ] Vec n
abbrev Space (X : Type u) [TopologicalSpace X] (n : ℕ) := C(X × Circle, Mat n)
abbrev turn (t : Action X) : Action (X × Circle) :=
  ⟨fun p => (t.act p.1,p.2⁻¹), (t.cont.comp continuous_fst).prodMk continuous_snd.inv,
    fun _ => Prod.ext (t.square _) (inv_inv _)⟩
abbrev over (E : RealBundle t) := pull E (show Map (turn t) t from
  ⟨ContinuousMap.fst, fun _ => rfl⟩)

variable (S : RealGluing.Split E N)

def around : RealGluing.Split (over E) N where
  i := ⟨fun p => S.i.m p.1, fun p => S.i.real p.1, fun i j v =>
    (S.i.cont i.1 j.1 v).comp continuous_fst.continuousOn (fun _ h => h)⟩
  r := ⟨fun p => S.r.m p.1, fun p => S.r.real p.1, fun i j v =>
    (S.r.cont i.1 j.1 v).comp continuous_fst.continuousOn (fun _ h => h)⟩
  left p := S.left p.1

def along : RealGluing.Split (cylE E) N where
  i := ⟨fun p => S.i.m p.1, fun p => S.i.real p.1, fun i j v =>
    (S.i.cont i.1 j.1 v).comp continuous_fst.continuousOn (fun _ h => h)⟩
  r := ⟨fun p => S.r.m p.1, fun p => S.r.real p.1, fun i j v =>
    (S.r.cont i.1 j.1 v).comp continuous_fst.continuousOn (fun _ h => h)⟩
  left p := S.left p.1

def lifted {f : Maps E} (h : Loop f) : Morph (over E) (over E) :=
  ⟨fun p => f p.1 p.2,fun p => h.2.1 p.1 p.2,fun i j => h.2.2 i.1 j.1⟩

def enc (x : X) (a : Module.End ℂ (E.F x)) : Mat N :=
  ((S.incl x).comp (a.comp (S.proj x))).toContinuousLinearMap

lemma encCont (a : Morph E E) : Continuous (fun x => enc S x (a.m x)) := by
  apply continuous_clm_apply.mpr
  intro v
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((Ops.comp S.i (Ops.comp a S.r)).cont x x v).continuousAt
    (by change Set.univ ∩ Set.univ ∈ _; simp)

def field {f : Maps E} (h : Loop f) : Space X N :=
  ⟨fun p => enc S p.1 (f p.1 p.2),encCont (around S) (lifted h)⟩

def symmMat (s : Action X) (A : X → Mat N) (c : Continuous A) :
    Morph (trivial s N) (trivial s N) :=
  average (fun x => (A x).toLinearMap) (fun _ _ _ _ _ _ =>
    c.continuousAt.clm_apply continuousAt_const)

lemma symm_apply (s : Action X) (A : X → Mat N) (c : Continuous A) (x : X) (v : Vec N) :
    (symmMat s A c).m x v =
    (2 : ℂ)⁻¹ • (A x v + star (A (s.act x) (star v))) := by
  let m : FieldMap (trivial s N) (trivial s N) := fun y => (A y).toLinearMap
  have h : @star (Vec N) _ (twist m x v : Vec N) = A (s.act x) (star v) := twist_right m x v
  rw [← h,@star_star (Vec N) _ (twist m x v)]
  rfl

def decode (A : X → Mat N) (c : Continuous A) : Morph E E :=
  Ops.comp S.r (Ops.comp (symmMat t A c) S.i)

def result (A : X × Circle → Mat N) (c : Continuous A) : Maps E :=
  fun x w => (decode (around S) A c).m (x,w)

lemma resultLoop (A : X × Circle → Mat N) (c : Continuous A)
    (b : ∀ x w, Function.Bijective (result S A c x w)) : Loop (result S A c) :=
  ⟨b,fun x w => (decode (around S) A c).real (x,w),
    fun i j => (decode (around S) A c).cont (i,1) (j,1)⟩

lemma result_eq {f : Maps E} (h : Loop f) (A : X × Circle → Mat N) (c : Continuous A)
    (x : X) (w : Circle) (e : A (x,w) = field S h (x,w))
    (d : A (t.act x,w⁻¹) = field S h (t.act x,w⁻¹)) :
    result S A c x w = f x w := by
  let B := Ops.comp (around S).i (Ops.comp (lifted h) (around S).r)
  apply LinearMap.ext
  intro v
  let u := S.incl x v
  have q : field S h (t.act x,w⁻¹) (star u) = star (field S h (x,w) u) :=
    B.real (x,w) u
  change S.proj x ((symmMat (turn t) A c).m (x,w) u) = _
  rw [symm_apply,e]
  change S.proj x ((2 : ℂ)⁻¹ • (field S h (x,w) u + star (A (t.act x,w⁻¹) (star u)))) = _
  rw [d,q,star_star,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  change S.proj x (S.incl x (f x w (S.proj x (S.incl x v)))) = _
  rw [S.proj_incl,S.proj_incl]

variable {P : Type u} [TopologicalSpace P]

abbrev par (E : RealBundle t) (P : Type u) [TopologicalSpace P] :=
  pull E (show Map (times (fixed P) t) t from ⟨ContinuousMap.snd,fun _ => rfl⟩)

def param : RealGluing.Split (par E P) N where
  i := ⟨fun p => S.i.m p.2, fun p => S.i.real p.2, fun i j v =>
    (S.i.cont i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)⟩
  r := ⟨fun p => S.r.m p.2, fun p => S.r.real p.2, fun i j v =>
    (S.r.cont i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)⟩
  left p := S.left p.2

lemma nearby [CompactSpace X] {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (F : Space Y N) (L : Space Y N → X × Circle → Mat N)
    (hc : Continuous (fun y : Space Y N × (X × Circle) => L y.1 y.2))
    (hu : ∀ x w, Function.Bijective (result S (L F)
      (hc.comp (continuous_const.prodMk continuous_id)) x w)) :
    ∃ A : Space Y N, Expansion ⇑A ∧ Loop (result S (L A)
      (hc.comp (continuous_const.prodMk continuous_id))) := by
  let M := decode (param (around S)) _ hc
  have eq (a : Space Y N) (x : X) (w : Circle) :
      M.m (a,x,w) = result S (L a) (hc.comp (continuous_const.prodMk continuous_id)) x w := by
    apply LinearMap.ext
    intro v
    change S.proj x ((symmMat _ _ hc).m (a,x,w) (S.incl x v)) =
      S.proj x ((symmMat (turn t) (L a) (hc.comp (continuous_const.prodMk continuous_id))).m (x,w) (S.incl x v))
    rw [symm_apply,symm_apply]
    rfl
  let bad := {y | Function.Bijective (M.m y)}ᶜ
  have closed : IsClosed bad := (open_bijective M).isClosed_compl
  have h : F ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨a,x,w⟩,ht,rfl⟩
    apply ht
    change Function.Bijective (M.m (a,x,w))
    rw [eq]
    exact hu x w
  obtain ⟨A,hA,ha⟩ := (FamilyLoops.Laurent.dense (X := Y) (V := Mat N)).exists_mem_open
    (isClosedMap_fst_of_compactSpace bad closed).isOpen_compl ⟨F,h⟩
  refine ⟨A,hA,resultLoop S _ _ fun x w => ?_⟩
  rw [← eq]
  exact Classical.byContradiction fun k => ha ⟨(A,x,w),k,rfl⟩

lemma encExpansion {n : ℕ} (a : Coeff E n) (m : ℕ) :
    Expansion (fun y : X × Circle => enc S y.1 (laurent m a y.1 y.2)) := by
  let T := fun (i : Fin (n+1)) (p : X × Circle) =>
    (BottSpec.z p.2)^((i.val : ℤ)-m) • enc S p.1 ((a i).m p.1)
  convert Expansion.sum Finset.univ T (fun i => Expansion.term _ _ (encCont S (a i))) using 1
  funext p
  apply ContinuousLinearMap.ext
  intro v
  change S.incl p.1 (laurent m a p.1 p.2 (S.proj p.1 v)) = _
  simp only [laurent,poly,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,
    Finset.smul_sum,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [T,_root_.smul_apply,zpow_sub₀ (nz _),zpow_natCast,div_eq_mul_inv,
    ← mul_smul]
  rw [mul_comm]
  rfl

lemma form (A : X × Circle → Mat N) (c : Continuous A) (h : Expansion A) :
    ∃ m n, ∃ a : Coeff E n, result S A c = laurent m a := by
  obtain ⟨m,b,hb⟩ := h.form.exists
  let a : Coeff E (m+m) := fun i => decode S (b i) (b i).continuous
  refine ⟨m,m+m,a,?_⟩
  funext x w
  apply LinearMap.ext
  intro v
  let u := S.incl x v
  change S.proj x ((symmMat (turn t) A c).m (x,w) u) = _
  rw [symm_apply]
  change S.proj x ((2 : ℂ)⁻¹ • (A (x,w) u + star (A (t.act x,w⁻¹) (star u)))) = _
  have hw : BottSpec.z w⁻¹ = star (BottSpec.z w) := Circle.coe_inv_eq_conj w
  have hs (z : ℂ) (v : Vec N) : star (z • v) = star z • star v := by
    funext i
    exact map_mul conj z (v i)
  rw [hb,hb,hw]
  simp only [_root_.smul_apply,_root_.sum_apply,hs,star_sum,
    star_inv₀,star_pow,star_star,← smul_add,← Finset.sum_add_distrib]
  rw [smul_comm,map_smul,Finset.smul_sum,map_sum]
  simp only [laurent,poly,LinearMap.smul_apply,LinearMap.sum_apply]
  change _ = ((BottSpec.z w)^m)⁻¹ • (∑ i, (BottSpec.z w)^i.val • (a i).m x v)
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = _ • S.proj x ((symmMat t (b i) (b i).continuous).m x u)
  rw [symm_apply,smul_comm,map_smul]

lemma slice (A : (X × I) × Circle → Mat N) (c : Continuous A)
    (s : I) (B : X × Circle → Mat N) (d : Continuous B)
    (h : ∀ x w, A ((x,s),w) = B (x,w)) (x : X) (w : Circle) :
    result (along S) A c (x,s) w = result S B d x w := by
  apply LinearMap.ext
  intro v
  change S.proj x ((symmMat (turn (cylinder t)) A c).m ((x,s),w) (S.incl x v)) =
    S.proj x ((symmMat (turn t) B d).m (x,w) (S.incl x v))
  rw [symm_apply,symm_apply,h]
  erw [h (t.act x) w⁻¹]

variable [CompactSpace X] [T2Space X]
include S in
lemma absolute (f : Maps E) (h : Loop f) :
    ∃ m n, ∃ a : Coeff E n, PathOf f (laurent m a) false := by
  let F := field S h
  let p : Time X → X × Circle := fun y => (y.1.1,y.2)
  let L : Space X N → Time X → Mat N := fun A y =>
    F (p y) + (y.1.2.val : ℂ) • (A (p y) - F (p y))
  have hc : Continuous (fun y : Space X N × Time X => L y.1 y.2) := by
    have cp : Continuous (fun y : Space X N × Time X => p y.2) :=
      continuous_snd.fst.fst.prodMk continuous_snd.snd
    have cf := F.continuous.comp cp
    exact cf.add ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_snd.fst.snd)).smul
        ((continuous_fst.eval cp).sub cf))
  have base (x : X) (w : Circle) : result S F F.continuous x w = f x w :=
    result_eq S h _ _ _ _ rfl rfl
  have hu (x : X × I) (w : Circle) : Function.Bijective (result (along S) (L F)
      (hc.comp (continuous_const.prodMk continuous_id)) x w) := by
    obtain ⟨x,s⟩ := x
    rw [slice S (L F) (hc.comp (continuous_const.prodMk continuous_id)) s F F.continuous (by intros; simp [L,p]) x w,base]
    exact h.1 _ _
  obtain ⟨A,hA,hL⟩ := nearby (along S) F L hc hu
  obtain ⟨m,n,a,ea⟩ := form S A A.continuous hA
  refine ⟨m,n,a,_,hL,?_,?_,by simp⟩
  · intro x w
    exact (slice S _ _ 0 F F.continuous (by intro y z; simp [L,p]; exact zero_smul ℂ (A (y,z) - F (y,z))) x w).trans (base x w)
  · intro x w
    rw [← ea]
    apply slice S
    intros
    simp [L,p]

include S in
lemma relative (m n r k : ℕ) (a : Coeff E n) (b : Coeff E k)
    (path : PathOf (laurent m a) (laurent r b) false) :
    ∃ l d, ∃ c : Coeff (cylE E) d,
      (∀ x w, laurent l c (x,0) w = laurent m a x w) ∧
      (∀ x w, laurent l c (x,1) w = laurent r b x w) ∧ Loop (laurent l c) := by
  obtain ⟨f,h,h0,h1,_⟩ := path
  let F := field (along S) h
  let u : X × I → ℂ := fun x => x.2.val
  have cu : Continuous u := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  let err (s : I) (A : Space (X × I) N) (y : Time X) :=
    F (endpoint s y) - A (endpoint s y)
  let L (A : Space (X × I) N) (y : Time X) :=
    A y + (1 - u y.1) • err 0 A y + u y.1 • err 1 A y
  have hc : Continuous (fun y : Space (X × I) N × Time X => L y.1 y.2) := by
    have ce (s : I) : Continuous (fun y : Space (X × I) N × Time X => err s y.1 y.2) :=
      (F.continuous.comp ((endpointCont s).comp continuous_snd)).sub
        (continuous_fst.eval ((endpointCont s).comp continuous_snd))
    have ct := cu.comp (continuous_snd (X := Space (X × I) N) (Y := Time X)).fst
    exact ((continuous_fst.eval continuous_snd).add
      ((continuous_const.sub ct).smul (ce 0))).add (ct.smul (ce 1))
  have hu (x : X × I) (w : Circle) : Function.Bijective (result (along S) (L F)
      (hc.comp (continuous_const.prodMk continuous_id)) x w) := by
    rw [result_eq (along S) h (L F) (hc.comp (continuous_const.prodMk continuous_id)) x w (by simp [L,err,F]) (by simp [L,err,F])]
    exact h.1 _ _
  obtain ⟨A,hA,loop⟩ := nearby (along S) F L hc hu
  have he0 : Expansion (fun y => F (endpoint 0 y)) := by
    convert (encExpansion S a m).reindex (fun y : X × I => y.1) continuous_fst using 1
    funext y
    exact congrArg (enc S y.1.1) (h0 y.1.1 y.2)
  have he1 : Expansion (fun y => F (endpoint 1 y)) := by
    convert (encExpansion S b r).reindex (fun y : X × I => y.1) continuous_fst using 1
    funext y
    exact congrArg (enc S y.1.1) (h1 y.1.1 y.2)
  have he : Expansion (L A) :=
    (hA.add ((he0.sub (hA.reindex _ (resetCont 0))).weight _ (continuous_const.sub cu))).add
      ((he1.sub (hA.reindex _ (resetCont 1))).weight u cu)
  have ca : Continuous (L A) := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨l,d,c,e⟩ := form (along S) _ ca he
  have e0 (x : X) (w : Circle) : L A ((x,0),w) = F ((x,0),w) := by
    simp [L,u,err,endpoint,reset]
    exact zero_smul ℂ (F ((x,1),w) - A ((x,1),w))
  have e1 (x : X) (w : Circle) : L A ((x,1),w) = F ((x,1),w) := by
    simp [L,u,err,endpoint,reset]
    exact (congrArg (fun v : Mat N => A ((x,1),w) + v + (F ((x,1),w) - A ((x,1),w)))
      (zero_smul ℂ (F ((x,0),w) - A ((x,0),w)))).trans (by simp)
  refine ⟨l,d,c,?_⟩
  rw [← e]
  exact ⟨fun x w => (result_eq _ h _ ca (x,0) w (e0 x w) (e0 _ _)).trans (h0 x w),
    fun x w => (result_eq _ h _ ca (x,1) w (e1 x w) (e1 _ _)).trans (h1 x w),loop⟩

theorem approximation : RealPencilSpec.approximationType.{u} := by
  intro X _ _ _ t E
  obtain ⟨N,i,r,h⟩ := RealGluing.retract E
  let S : RealGluing.Split E N := ⟨i,r,h⟩
  exact ⟨absolute S,relative S⟩

end IndexGeometry.TOP05.RealLaurent
