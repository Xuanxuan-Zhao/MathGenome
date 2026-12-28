import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFreeAlgebra
noncomputable section
open CategoryTheory Opposite
namespace JointTopology.Homotopy.C5_11
open PL HFreeAlgebra
universe u v
abbrev Minimal := PL.Minimal
abbrev Model : PL.ModelType.{u,v} := PL.Model.{u,v}

theorem spaceLaws : PL.spaceLaws.{u} := by
  intro S P
  constructor
  · intro X a
    unfold spacePull
    rw [CategoryTheory.Functor.map_id]
    exact P.identity _ _
  · intro X Y Z f g a
    unfold spacePull
    rw [CategoryTheory.Functor.map_comp]
    exact P.composition _ _ _

theorem lower : PL.lower.{u} := by
  intro A M n x
  let U := Algebra.adjoin ℚ {a : A | ∃ i < n, ∃ y, a = M.e (generator M.V i y)}
  have aux (i : ℕ) (hi : i < n) (a : A) (ha : a ∈ A.grade i) : a ∈ U := by
    obtain ⟨z,rfl⟩ := M.e.surjective a
    replace ha := (M.graded i z).mp ha
    induction ha using Submodule.span_induction with
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ h k => rw [map_add]; exact U.add_mem h k
    | smul _ _ _ h => rw [map_smul]; exact U.smul_mem h _
    | mem z hz =>
      change Monomial M.V i z at hz
      induction hz with
      | unit => rw [map_one]; exact U.one_mem
      | cons j y _ ih =>
        rw [map_mul]
        exact U.mul_mem (Algebra.subset_adjoin ⟨j,by omega,y,rfl⟩) (ih (by omega))
  apply (show _ ≤ U.toSubmodule from Submodule.span_le.mpr ?_) (M.decomposable n x)
  rintro _ ⟨i,j,hi,hj,h,a,ha,b,hb,rfl⟩
  exact U.mul_mem (aux i (by omega) a ha) (aux j (by omega) b hb)

section Simplex
variable (n : ℕ)
abbrev W (i : ℕ) := Fin (if i < 2 then n else 0) →₀ ℚ
def delta : ∀ i, W n i →ₗ[ℚ] Lambda (W n)
  | 0 => generator (W n) 1
  | _+1 => 0

theorem delta_deg : ∀ i x, delta n i x ∈ lambdaGrade (W n) (i+1)
  | 0, x => gen_mem (W n) 1 x
  | _+1, _ => zero_mem _

def D := (extension (W n) (delta n) (delta_deg n)).choose
theorem der : IsDifferential (lambdaGrade (W n)) (D n) :=
  (extension (W n) (delta n) (delta_deg n)).choose_spec.1.1
theorem dg (i x) : D n (generator (W n) i x) = delta n i x :=
  (extension (W n) (delta n) (delta_deg n)).choose_spec.1.2.1 i x

abbrev affine : CDGA where
  Carrier := Lambda (W n)
  grade := lambdaGrade (W n)
  comm := gradedComm _
  d := D n
  degree := (der n).1 _ _
  square := by
    apply (extension (W n) (delta n) (delta_deg n)).choose_spec.1.2.2
    intro i x
    cases i with
    | zero => exact dg n 1 x
    | succ i => exact map_zero (D n)
  leibniz := by
    intro a b
    induction a using DirectSum.Decomposition.inductionOn (lambdaGrade (W n)) with
    | zero => simp
    | add _ _ h k => simp only [add_mul,map_add,h,k]; abel
    | @homogeneous i a =>
      rw [(plain (W n)).parity_mem a.property,smul_mul_assoc]
      exact (der n).2 i a a.property b

abbrev varAt (i : Fin n) : affine n := generator (W n) 0 (Finsupp.single i 1)
variable (B : CDGA.{0}) (x : Fin n → B)
def images : ∀ i, W n i →ₗ[ℚ] B
  | 0 => Finsupp.linearCombination ℚ x
  | 1 => B.d.comp (Finsupp.linearCombination ℚ x)
  | _+2 => 0

theorem affine_free (hx : ∀ i, x i ∈ B.grade 0) :
    ∃! F : CDGA.Hom (affine n) B, ∀ i, F.toAlgHom (varAt n i) = x i := by
  have h0 (z : Fin n →₀ ℚ) : Finsupp.linearCombination ℚ x z ∈ B.grade 0 := by
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
  have hdeg (i z) : images n B x i z ∈ B.grade i := by
    match i with
    | 0 => exact h0 z
    | 1 => exact B.degree (h0 z)
    | _+2 => exact zero_mem _
  obtain ⟨F,hF,_⟩ := universal (W n) B (images n B x)
    (fun i j a b => B.comm (hdeg i a) (hdeg j b))
  have hc (i z) : F (D n (generator (W n) i z)) = B.d (F (generator (W n) i z)) := by
    rw [dg,hF]
    match i with
    | 0 => exact hF 1 z
    | 1 => exact (map_zero F).trans (B.square _).symm
    | _+2 => exact (map_zero F).trans (map_zero B.d).symm
  have both (i a) (ha : a ∈ lambdaGrade (W n) i) :
      F a ∈ B.grade i ∧ F (D n a) = B.d (F a) := by
    induction ha using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => simp only [map_add,h.2,k.2]; exact ⟨add_mem h.1 k.1,trivial⟩
    | smul _ _ _ h => simp only [map_smul,h.2]; exact ⟨Submodule.smul_mem _ _ h.1,trivial⟩
    | mem a ha =>
      change Monomial (W n) i a at ha
      induction ha with
      | unit =>
        rw [map_one,deriv_one (plain (W n)) _ (der n),map_zero,B.d_one]
        exact ⟨SetLike.one_mem_graded _,rfl⟩
      | cons j z _ ih =>
        have hz := hdeg j z
        rw [← hF] at hz
        rw [(der n).2 _ _ (gen_mem _ j z),map_add,map_smul,map_mul,map_mul,map_mul,
          B.leibniz,B.parity_mem hz,smul_mul_assoc,ih.2,hc]
        exact ⟨SetLike.mul_mem_graded hz ih.1,rfl⟩
  have chain (a) : F (D n a) = B.d (F a) := by
    induction a using DirectSum.Decomposition.inductionOn (lambdaGrade (W n)) with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | homogeneous a => exact (both _ _ a.property).2
  have ht (i) : F (varAt n i) = x i := by
    rw [varAt,hF,images,Finsupp.linearCombination_single,one_smul]
  refine ⟨⟨F,fun h => (both _ _ h).1,chain⟩,ht,?_⟩
  intro G hG
  have eq0 : G.toAlgHom.toLinearMap.comp (generator (W n) 0) =
      F.toLinearMap.comp (generator (W n) 0) := by
    apply Finsupp.lhom_ext
    intro i c
    rw [show Finsupp.single i c = c • Finsupp.single i (1 : ℚ) by simp,map_smul,map_smul]
    exact congrArg (c • ·) ((hG i).trans (ht i).symm)
  have eq : G.toAlgHom = F := by
    apply gen_ext
    intro i z
    match i with
    | 0 => exact LinearMap.congr_fun eq0 z
    | 1 =>
      have e : G.toAlgHom (generator (W n) 0 z) = F (generator (W n) 0 z) :=
        LinearMap.congr_fun eq0 z
      change G.toAlgHom (delta n 0 z) = F (delta n 0 z)
      rw [← dg,chain,← e]
      exact G.chain _
    | k+2 =>
      have ez : z = 0 := by
        ext i
        have hi := i.isLt
        simp at hi
      rw [ez,map_zero,map_zero,map_zero]
  cases G
  congr

def bary : Fin (n+1) → affine n := Fin.cases (1 - ∑ i, varAt n i) (varAt n)

theorem bary_sum : ∑ i, bary n i = 1 := by
  simp [Fin.sum_univ_succ,bary]

def simplex (m : SimplexCategory) : SimplexForms m where
  A := affine m.len
  t := bary m.len
  deg := by
    have h (i) : varAt m.len i ∈ (affine m.len).grade 0 := gen_mem (W m.len) 0 _
    intro i
    refine Fin.cases ?_ h i
    exact Submodule.sub_mem _ (SetLike.one_mem_graded _) (Submodule.sum_mem _ fun j _ => h j)
  total := bary_sum _
  dtotal := by rw [← map_sum,bary_sum]; exact (affine m.len).d_one
  universal := by
    intro T y hy hs
    obtain ⟨F,hF,hu⟩ := affine_free m.len T (fun i => y i.succ) (fun i => hy _)
    refine ⟨F,?_,fun G hG => hu G (fun i => hG i.succ)⟩
    intro i
    refine Fin.cases ?_ hF i
    change F.toAlgHom (1 - ∑ j, varAt m.len j) = y 0
    rw [map_sub,map_one,map_sum,← hs,Fin.sum_univ_succ]
    simp [hF]

end Simplex
section Pull
variable {m n p : SimplexCategory}
def fiberSum (f : m ⟶ n) (i : Vert n) : (simplex m).A :=
  ∑ j : Vert m, if f.toOrderHom j = i then (simplex m).t j else 0

theorem fiber_free (f : m ⟶ n) : ∃! F : CDGA.Hom (simplex n).A (simplex m).A,
    ∀ i, F.toAlgHom ((simplex n).t i) = fiberSum f i := by
  apply (simplex n).universal
  · intro i
    apply Submodule.sum_mem
    intro j _
    split
    · exact (simplex m).deg _
    · exact zero_mem _
  · unfold fiberSum
    rw [Finset.sum_comm]
    simpa using (simplex m).total

def restrictForm (f : m ⟶ n) := (fiber_free f).choose
theorem restrict_t (f : m ⟶ n) (i) :
    (restrictForm f).toAlgHom ((simplex n).t i) = fiberSum f i :=
  (fiber_free f).choose_spec.1 i

def system : SimplexSystem where
  form := simplex
  pull := restrictForm
  coord := restrict_t
  identity := by
    intro m a
    let I : CDGA.Hom (simplex m).A (simplex m).A :=
      ⟨AlgHom.id ℚ _,fun h => h,fun _ => rfl⟩
    have h : I = restrictForm (𝟙 m) := by
      apply (fiber_free _).choose_spec.2
      intro i
      change (simplex m).t i = ∑ j : Vert m, if j = i then (simplex m).t j else 0
      simp
    rw [← h]; rfl
  composition := by
    intro m n p f g a
    let F := restrictForm f
    let G := restrictForm g
    let H : CDGA.Hom (simplex p).A (simplex m).A :=
      ⟨F.toAlgHom.comp G.toAlgHom,fun h => F.graded (G.graded h),
        fun b => by simp only [AlgHom.comp_apply,G.chain,F.chain]⟩
    have h : H = restrictForm (f ≫ g) := by
      apply (fiber_free _).choose_spec.2
      intro i
      change (restrictForm f).toAlgHom ((restrictForm g).toAlgHom ((simplex p).t i)) = _
      rw [restrict_t]
      unfold fiberSum
      rw [map_sum]
      trans ∑ k : Vert n, ∑ j : Vert m, if g.toOrderHom k = i then (if f.toOrderHom j = k then (simplex m).t j else 0) else 0
      · apply Finset.sum_congr rfl
        intro k _
        by_cases e : g.toOrderHom k = i <;> simp [e,restrict_t,fiberSum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (f.toOrderHom j)]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    rw [← h]; rfl
end Pull

section Families
variable (S : SimplexSystem) (K : SSet.{u})

def piece (i : ℕ) : Submodule ℚ (Family S K) where
  carrier := {a | Compatible S K a ∧ ∀ m x, a m x ∈ (S.form m).A.grade i}
  zero_mem' := ⟨fun f x => map_zero _,fun _ _ => zero_mem _⟩
  add_mem' := by
    rintro a b ⟨ha,da⟩ ⟨hb,db⟩
    refine ⟨?_,fun m x => add_mem (da m x) (db m x)⟩
    intro m n f x
    simp only [Pi.add_apply,map_add,ha f x,hb f x]
  smul_mem' := by
    rintro r a ⟨ha,da⟩
    refine ⟨?_,fun m x => Submodule.smul_mem _ r (da m x)⟩
    intro m n f x
    simp only [Pi.smul_apply,map_smul,ha f x]

instance piecesMul : SetLike.GradedMonoid (piece S K) where
  one_mem := ⟨fun f _ => map_one _,fun _ _ => SetLike.one_mem_graded _⟩
  mul_mem := by
    rintro i j a b ⟨ha,da⟩ ⟨hb,db⟩
    refine ⟨?_,fun m x => SetLike.mul_mem_graded (da m x) (db m x)⟩
    intro m n f x
    simp only [Pi.mul_apply,map_mul,ha f x,hb f x]

abbrev totalSpace := ⨆ i, piece S K i
theorem inc (i) : piece S K i ≤ totalSpace S K := le_iSup _ i

def sections : Subalgebra ℚ (Family S K) where
  carrier := totalSpace S K
  zero_mem' := zero_mem _
  add_mem' := fun ha hb => add_mem ha hb
  one_mem' := inc S K 0 (SetLike.one_mem_graded _)
  algebraMap_mem' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact inc S K 0 (Submodule.smul_mem _ _ (SetLike.one_mem_graded _))
  mul_mem' := by
    intro a b ha hb
    change a*b ∈ totalSpace S K
    refine Submodule.iSup_induction (piece S K) (motive := fun c => c*b ∈ totalSpace S K) ha ?mem ?zero ?add
    case zero => rw [zero_mul]; exact zero_mem _
    case add => intro _ _ h k; rw [add_mul]; exact add_mem h k
    case mem =>
      intro i a ha
      refine Submodule.iSup_induction (piece S K) (motive := fun c => a*c ∈ totalSpace S K) hb ?mem ?zero ?add
      case zero => rw [mul_zero]; exact zero_mem _
      case add => intro _ _ h k; rw [mul_add]; exact add_mem h k
      case mem => intro j b hb; exact inc S K (i+j) (SetLike.mul_mem_graded ha hb)

def grade (i : ℕ) : Submodule ℚ (sections S K) :=
  (piece S K i).comap (sections S K).val.toLinearMap

instance gradeMul : SetLike.GradedMonoid (grade S K) where
  one_mem := SetLike.one_mem_graded (piece S K)
  mul_mem := by
    intro i j a b ha hb
    change a.val*b.val ∈ piece S K (i+j)
    exact SetLike.mul_mem_graded (show a.val ∈ piece S K i from ha)
      (show b.val ∈ piece S K j from hb)

theorem internal : DirectSum.IsInternal (grade S K) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    apply Submodule.disjoint_def.mpr
    intro a ha hb
    change a.val ∈ piece S K i at ha
    apply Subtype.ext
    funext m x
    let L : sections S K →ₗ[ℚ] (S.form m).A :=
      { toFun := fun b => GradedAlgebra.proj (S.form m).A.grade i (b.val m x)
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun _ _ => map_smul _ _ _ }
    have h : (⨆ j, ⨆ (_ : j ≠ i), grade S K j) ≤ LinearMap.ker L := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      intro b hbj
      change b.val ∈ piece S K j at hbj
      exact DirectSum.decompose_of_mem_ne _ (hbj.2 m x) hj
    exact (DirectSum.decompose_of_mem_same _ (ha.2 m x)).symm.trans (h hb)
  · apply eq_top_iff.mpr
    rintro ⟨a,ha⟩ _
    change a ∈ totalSpace S K at ha
    suffices ∀ b, b ∈ totalSpace S K → ∃ c : sections S K,
        c ∈ (⨆ i, grade S K i) ∧ c.val = b by
      obtain ⟨c,hc,e⟩ := this a ha
      exact (show c = ⟨a,ha⟩ from Subtype.ext e) ▸ hc
    intro b hb
    refine Submodule.iSup_induction (piece S K) (motive := fun b => ∃ c : sections S K, c ∈ (⨆ i, grade S K i) ∧ c.val = b) hb ?mem ?zero ?add
    case zero => exact ⟨0,zero_mem _,rfl⟩
    case add =>
      intro a b h k
      obtain ⟨c,hc,rfl⟩ := h
      obtain ⟨d,hd,rfl⟩ := k
      exact ⟨c+d,add_mem hc hd,rfl⟩
    case mem =>
      intro i b hb
      exact ⟨⟨b,inc S K i hb⟩, (le_iSup (grade S K) i : grade S K i ≤ _) hb,rfl⟩

instance gradingSections : GradedAlgebra (grade S K) :=
  { gradeMul S K, (internal S K).chooseDecomposition with }

def pointD : Family S K →ₗ[ℚ] Family S K where
  toFun a m x := (S.form m).A.d (a m x)
  map_add' _ _ := by funext m x; exact map_add _ _ _
  map_smul' _ _ := by funext m x; exact map_smul _ _ _

theorem pointD_deg {i a} (ha : a ∈ piece S K i) : pointD S K a ∈ piece S K (i+1) := by
  refine ⟨?_,fun m x => (S.form m).A.degree (ha.2 m x)⟩
  intro m n f x
  exact ((S.pull f).chain _).trans (congrArg (S.form m).A.d (ha.1 f x))

def diff : sections S K →ₗ[ℚ] sections S K :=
  ((pointD S K).comp (sections S K).val.toLinearMap).codRestrict
    (sections S K).toSubmodule (by
      intro a
      change pointD S K a.val ∈ totalSpace S K
      obtain ⟨a,ha⟩ := a
      change pointD S K a ∈ totalSpace S K
      refine Submodule.iSup_induction (piece S K) (motive := fun c => pointD S K c ∈ totalSpace S K) ha ?mem ?zero ?add
      case zero => rw [map_zero]; exact zero_mem _
      case add => intro _ _ h k; rw [map_add]; exact add_mem h k
      case mem =>
        intro i a ha; exact inc S K _ (pointD_deg S K ha))

theorem parity_eval (a : sections S K) (m) (x : K.obj (op m)) :
    (parity (grade S K) a).val m x = parity (S.form m).A.grade (a.val m x) := by
  induction a using DirectSum.Decomposition.inductionOn (grade S K) with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | @homogeneous i a =>
    have ha : a.val.val ∈ piece S K i := a.property
    rw [(S.form m).A.parity_mem (ha.2 m x)]
    have e : parity (grade S K) a.val = ((-1 : ℚ)^i) • a.val := by
      simp [parity,DirectSum.decompose_of_mem _ a.property]
      exact DirectSum.toModule_lof ℚ (φ := fun j => ((-1 : ℚ)^j) • (grade S K j).subtype)
        i a
    rw [e]; rfl

abbrev forms : CDGA.{u} where
  Carrier := sections S K
  grade := grade S K
  comm := by
    intro i j a b ha hb
    change a.val ∈ piece S K i at ha
    change b.val ∈ piece S K j at hb
    apply Subtype.ext
    funext m x
    exact (S.form m).A.comm (ha.2 m x) (hb.2 m x)
  d := diff S K
  degree := by
    intro i a ha
    exact pointD_deg S K (show a.val ∈ piece S K i from ha)
  square := by
    intro a
    apply Subtype.ext
    funext m x
    exact (S.form m).A.square (a.val m x)
  leibniz := by
    intro a b
    apply Subtype.ext
    funext m x
    change (S.form m).A.d (a.val m x * b.val m x) =
      (S.form m).A.d (a.val m x) * b.val m x +
        (parity (grade S K) a).val m x * (S.form m).A.d (b.val m x)
    rw [parity_eval,(S.form m).A.leibniz]

def evaluate (m) (x : K.obj (op m)) : CDGA.Hom (forms S K) (S.form m).A where
  toFun a := a.val m x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  graded := by
    intro i a ha
    change a.val ∈ piece S K i at ha
    exact ha.2 m x
  chain _ := rfl

def assignments : Assignments S K where
  A := forms S K
  ev := evaluate S K
  compatible := by
    intro a
    change Compatible S K a.val
    refine Submodule.iSup_induction (piece S K) (motive := Compatible S K) a.property
      (fun _ _ h => h.1) (fun f x => map_zero _) ?_
    intro a b ha hb m n f x
    simp only [Pi.add_apply,map_add,ha f x,hb f x]
  separate := fun _ _ h => Subtype.ext (funext fun m => funext (h m))
  realize := fun i a h d => ⟨⟨a,inc S K i ⟨h,d⟩⟩,⟨h,d⟩,fun _ _ => rfl⟩

variable {K} {L : SSet.{u}} (f : K ⟶ L)
def pre (a : Family S L) : Family S K := fun m x => a m (f.app (op m) x)

theorem pre_deg {i a} (h : a ∈ piece S L i) : pre S f a ∈ piece S K i := by
  refine ⟨?_,fun m x => h.2 m _⟩
  intro m n g x
  unfold pre
  rw [h.1 g]
  exact congrArg (a m) (ConcreteCategory.congr_hom (f.naturality g.op) x).symm

theorem pre_mem (a : forms S L) : pre S f a.val ∈ totalSpace S K := by
  refine Submodule.iSup_induction (piece S L)
    (motive := fun b => pre S f b ∈ totalSpace S K) a.property
    (fun i _ h => inc S K i (pre_deg S f h)) (zero_mem _) ?_
  exact fun _ _ h k => add_mem h k

def pullback : CDGA.Hom (forms S L) (forms S K) where
  toFun a := ⟨pre S f a.val,pre_mem S f a⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  graded := by
    intro i a ha
    exact pre_deg S f (show a.val ∈ piece S L i from ha)
  chain _ := rfl

def polynomialForms : PolynomialForms.{u} S where
  obj := assignments S
  pull := pullback S
  eval_pull := by intros; rfl
  identity := by intros; rfl
  composition := by intros; rfl
end Families

theorem construction : PL.construction.{u} :=
  ⟨⟨system⟩, fun S => ⟨polynomialForms S⟩⟩

end JointTopology.Homotopy.C5_11
