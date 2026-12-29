import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SimonsIdentity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SphericalGaussCodazzi
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section
open scoped InnerProductSpace ContDiff Topology
open Filter Set
namespace A056.SmoothLink.Geo

variable {n : ℕ} {S : Set (E n)} {T : E n → Submodule ℝ (E n)}
  {ν X Y Z W : E n → E n} {x : E n}
  {ι : Type} [Fintype ι]


abbrev P (T : E n → Submodule ℝ (E n)) (v : E n) := fun y => project T y v
/-- Project the constant argument before differentiating the normal. Thus B is minus the shape operator. -/
abbrev B (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ν : E n → E n) (v : E n) :=
  D S (P T v) ν

/-- Covariant derivative of B in direction X, applied to a projected constant field. -/
def J (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ν X : E n → E n)
    (v : E n) (y : E n) :=
  connection S T X (B S T ν v) y - D S (connection S T X (P T v)) ν y

/-- Contract in a fixed ambient basis, so the resulting function can be differentiated. -/
def amb (A L : E n → E n → E n) (y : E n) :=
  ∑ i, ⟪A (stdOrthonormalBasis ℝ (E n) i) y,L (stdOrthonormalBasis ℝ (E n) i) y⟫_ℝ

structure Family (S : Set (E n)) (T : E n → Submodule ℝ (E n))
    (A : E n → E n → E n) : Prop where
  field : ∀ v, TangentField S T (A v)
  linear : ∀ y ∈ S, IsLinearMap ℝ (fun v => A v y)
  factor : ∀ y ∈ S, ∀ v, A (project T y v) y = A v y

lemma innerP {u v : E n} (hu : u ∈ T x) :
    ⟪u,project T x v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [project,← Submodule.inner_starProjection_left_eq_right]
  rw [← show project T x u = (T x).starProjection u from rfl,fixP hu]

lemma smSum {f : ι → E n → ℝ} (h : ∀ i, Smooth S (f i)) :
    Smooth S (fun y => ∑ i, f i y) := by
  intro y hy
  choose b hb he using fun i => h i y hy
  refine ⟨fun z => ∑ i, b i z, ContDiffAt.sum (fun i _ => hb i),?_⟩
  filter_upwards [eventually_all.mpr he] with z hz
  exact Finset.sum_congr rfl (fun i _ => hz i)

lemma smAmb {A L : E n → E n → E n} (a : Family S T A) (l : Family S T L) :
    Smooth S (amb A L) :=
  smSum (f := fun i y => ⟪A (stdOrthonormalBasis ℝ (E n) i) y,
    L (stdOrthonormalBasis ℝ (E n) i) y⟫_ℝ)
    (fun _ => (a.field _).1.innerS (l.field _).1)

variable (g : Geo S T ν)
include g

lemma sumD (hx : x ∈ S) (hX : TangentField S T X) {f : ι → E n → ℝ}
    (h : ∀ i, Smooth S (f i)) :
    D S X (fun y => ∑ i, f i y) x = ∑ i, D S X (f i) x := by
  rw [show (fun y => ∑ i, f i y) = ∑ i, f i by ext; simp]
  rw [g.evalD hx hX (HasFDerivWithinAt.sum (u := Finset.univ) fun i _ => (h i).diff hx)]
  simp [D]

lemma famP : Family S T (P T) :=
  ⟨g.parallel,fun y _ => ⟨map_add (project T y),map_smul (project T y)⟩,
    fun _ _ _ => fixP (memP _ _ _)⟩

lemma famB : Family S T (B S T ν) := by
  refine ⟨fun v => g.dN (g.parallel v),fun y _ => ⟨?_,?_⟩,?_⟩ <;>
    intros <;> simp [B,D,P,map_add,map_smul,fixP (memP _ _ _)]

lemma fieldJ (hX : TangentField S T X) (v : E n) :
    TangentField S T (J S T ν X v) := by
  have a := g.conn hX (g.famB.field v)
  have b := g.dN (g.conn hX (g.parallel v))
  exact ⟨a.1.subS b.1,fun y hy => (T y).sub_mem (a.2 y hy) (b.2 y hy)⟩

lemma pairJ (hx : x ∈ S) (hX : TangentField S T X) (v : E n)
    (hZ : TangentField S T Z) :
    ⟪Z x,J S T ν X v x⟫_ℝ = C S T ν X (P T v) Z x := by
  rw [g.expandC hx hX (g.parallel v) hZ,J,inner_sub_right,connection,innerP (hZ.2 x hx)]
  rfl



set_option maxHeartbeats 800000 in
lemma famJ (hX : TangentField S T X) : Family S T (J S T ν X) := by
  have eq (y) (hy : y ∈ S) (w v : E n) :
      ⟪w,J S T ν X v y⟫_ℝ = C S T ν X (P T v) (P T w) y := by
    rw [← g.pairJ hy hX v (g.parallel w),real_inner_comm, real_inner_comm (J S T ν X v y) (project T y w)]
    exact (innerP ((g.fieldJ hX v).2 y hy)).symm
  refine ⟨g.fieldJ hX,?_,?_⟩
  · intro y hy
    obtain ⟨b,hb,e⟩ := g.normal.1 y hy
    constructor
    · intro v u
      apply ext_inner_left ℝ
      intro w
      simp only [inner_add_right,eq y hy,g.formulaC hy hX (g.parallel _) (g.parallel _) hb e]
      simp only [H,D,inner_add_left,inner_add_right,add_smul,neg_add,map_add]
      ring
    · intro c v
      apply ext_inner_left ℝ
      intro w
      simp only [real_inner_smul_right,eq y hy,g.formulaC hy hX (g.parallel _) (g.parallel _) hb e]
      simp only [H,D,real_inner_smul_left,real_inner_smul_right,inner_add_right,
        map_add,map_smul,map_neg,neg_smul,inner_neg_right]
      ring
  · intro y hy v
    apply ext_inner_left ℝ
    intro w
    rw [eq y hy,eq y hy]
    exact g.sameC hy hX (g.parallel _) (g.parallel _) hX (g.parallel _) (g.parallel _)
      rfl (fixP (memP _ _ _)) rfl

omit g in
lemma expandAmb (A L : E n →ₗ[ℝ] E n) (v : E n) :
    (∑ i, ⟪v,stdOrthonormalBasis ℝ (E n) i⟫_ℝ *
      ⟪A v,L (stdOrthonormalBasis ℝ (E n) i)⟫_ℝ) = ⟪A v,L v⟫_ℝ := by
  have h := congrArg (fun w => ⟪A v,L w⟫_ℝ) ((stdOrthonormalBasis ℝ (E n)).sum_repr' v)
  simpa only [map_sum,map_smul,inner_sum,real_inner_smul_right,real_inner_comm v] using h

/-- At x, split the ambient contraction into a tangent basis and the two unit normals.
The maps can be evaluated at a different point, as needed to differentiate the identity. -/
lemma adapted (hx : x ∈ S) (b : OrthonormalBasis ι ℝ (T x)) (A L : E n →ₗ[ℝ] E n) :
    (∑ i, ⟪A (stdOrthonormalBasis ℝ (E n) i),L (stdOrthonormalBasis ℝ (E n) i)⟫_ℝ) =
    (∑ i, ⟪A (b i),L (b i)⟫_ℝ) + ⟪A x,L x⟫_ℝ + ⟪A (ν x),L (ν x)⟫_ℝ := by
  have decomp (v : E n) : A v =
      (∑ i, ⟪(b i : E n),v⟫_ℝ • A (b i)) + ⟪x,v⟫_ℝ • A x + ⟪ν x,v⟫_ℝ • A (ν x) := by
    have e : project T x v = ∑ i, ⟪(b i : E n),v⟫_ℝ • (b i : E n) := by
      rw [project,Submodule.starProjection_apply,b.orthogonalProjectionOnto_apply_eq_sum,
        Submodule.coe_sum]
      rfl
    rw [g.proj hx,real_inner_comm x v,real_inner_comm (ν x) v] at e
    have k := congrArg A e
    simp only [map_sub,map_sum,map_smul] at k
    rw [← k]
    abel
  conv_lhs => arg 2; ext i; rw [decomp]
  simp only [inner_add_left,sum_inner,real_inner_smul_left,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [expandAmb]


variable {A L : E n → E n → E n}

omit g in
lemma nullFam (a : Family S T A) (hx : x ∈ S) {v : E n} (hv : v ∈ (T x)ᗮ) :
    A v x = 0 := by
  rw [← a.factor x hx v,projZero hv]
  exact map_zero ((a.linear x hx).mk' _)

lemma traceEq (hx : x ∈ S) (b : OrthonormalBasis ι ℝ (T x))
    (a : Family S T A) (l : Family S T L) :
    amb A L x = ∑ i, ⟪A (b i) x,L (b i) x⟫_ℝ := by
  have e : amb A L x = (∑ i, ⟪A (b i) x,L (b i) x⟫_ℝ) +
      ⟪A x x,L x x⟫_ℝ + ⟪A (ν x) x,L (ν x) x⟫_ℝ :=
    g.adapted hx b ((a.linear x hx).mk' _) ((l.linear x hx).mk' _)
  simpa only [nullFam a hx (g.radial hx),nullFam a hx (g.normalMem hx),
    inner_zero_left,add_zero] using e

/-- The two normal terms vanish to first order because both factors vanish at x. -/
lemma traceD (hx : x ∈ S) (hX : TangentField S T X) (b : OrthonormalBasis ι ℝ (T x))
    (a : Family S T A) (l : Family S T L) :
    D S X (amb A L) x =
      ∑ i, D S X (fun y => ⟪A (b i) y,L (b i) y⟫_ℝ) x := by
  let f := fun v y => ⟪A v y,L v y⟫_ℝ
  have hf (v) : Smooth S (f v) := (a.field v).1.innerS (l.field v).1
  have z (v) (hv : v ∈ (T x)ᗮ) : D S X (f v) x = 0 := by
    unfold f
    rw [g.innerD hx hX (a.field v).1 (l.field v).1,nullFam a hx hv,nullFam l hx hv]
    simp
  have e (y) (hy : y ∈ S) : amb A L y - f (ν x) y - f x y = ∑ i, f (b i) y := by
    have k : amb A L y = (∑ i, f (b i) y) + f x y + f (ν x) y :=
      g.adapted hx b ((a.linear y hy).mk' _) ((l.linear y hy).mk' _)
    rw [k,add_sub_cancel_right,add_sub_cancel_right]
  have d := g.extD hx hX (((smAmb a l).subS (hf (ν x))).subS (hf x))
    (b := fun y => ∑ i, f (b i) y) e
  rw [g.subD hx hX ((smAmb a l).subS (hf (ν x))) (hf x),
      g.subD hx hX (smAmb a l) (hf (ν x)),z x (g.radial hx),z _ (g.normalMem hx),
      sub_zero,sub_zero,g.sumD hx hX (f := fun i => f (b i)) (fun i => hf _)] at d
  exact d


abbrev std (T : E n → Submodule ℝ (E n)) (x : E n) := stdOrthonormalBasis ℝ (T x)
abbrev Q (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ν : E n → E n) :=
  fun y => tensorNorm T (secondForm S T ν) y ^ 2
abbrev MinH (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ν : E n → E n) :=
  ∀ y ∈ S, ∑ i, secondForm S T ν y ![frame T y i,frame T y i] = 0

omit g in
lemma sumCons {k : ℕ} (f : (Fin (k+1) → ι) → ℝ) :
    ∑ a, f a = ∑ i, ∑ a : Fin k → ι, f (Fin.cons i a) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => ι)) f,Fintype.sum_prod_type]
  rfl

omit g in
lemma sumPair (f : (Fin 2 → ι) → ℝ) :
    ∑ a, f a = ∑ i, ∑ j, f ![i,j] := by
  rw [sumCons]
  apply Finset.sum_congr rfl
  intro i _
  rw [sumCons]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_unique]
  congr 1

omit g in
lemma parse (b : OrthonormalBasis ι ℝ (T x)) {v : E n} (hv : v ∈ T x) :
    ∑ i, (-⟪(b i : E n),v⟫_ℝ)^2 = ⟪v,v⟫_ℝ := by
  refine Eq.trans ?_ (b.sum_inner_mul_inner ⟨v,hv⟩ ⟨v,hv⟩)
  apply Finset.sum_congr rfl
  intro i _
  change _ = ⟪v,(b i : E n)⟫_ℝ * ⟪(b i : E n),v⟫_ℝ
  rw [neg_sq,sq,real_inner_comm v]

lemma formB (hx : x ∈ S) {u v : E n} (hu : u ∈ T x) (hv : v ∈ T x) :
    secondForm S T ν x ![u,v] = -⟪v,B S T ν u x⟫_ℝ := by
  rw [g.form hx hu hv]
  simp only [B,D,P,fixP hu]

lemma normQ (hx : x ∈ S) : Q S T ν x = amb (B S T ν) (B S T ν) x := by
  unfold Q tensorNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),sumPair,
    g.traceEq hx (std T x) g.famB g.famB]
  apply Finset.sum_congr rfl
  intro i _
  rw [← parse (std T x) ((g.famB.field _).2 x hx)]
  apply Finset.sum_congr rfl
  intro j _
  change secondForm S T ν x ![frame T x i,frame T x j] ^ 2 = _
  exact congrArg (fun t : ℝ => t^2) (g.formB hx (std T x i).prop (std T x j).prop)

lemma gradQ (hx : x ∈ S) :
    tensorNorm T (covariant S T (secondForm S T ν)) x ^ 2 =
      ∑ i, amb (J S T ν (P T (frame T x i))) (J S T ν (P T (frame T x i))) x := by
  unfold tensorNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),sumCons]
  apply Finset.sum_congr rfl
  intro i _
  have a := g.parallel (frame T x i)
  rw [sumPair,g.traceEq hx (std T x) (g.famJ a) (g.famJ a)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← parse (std T x) ((g.fieldJ a _).2 x hx)]
  apply Finset.sum_congr rfl
  intro k _
  have e := g.cov hx a (g.parallel (frame T x j)) (g.parallel (frame T x k))
  rw [← g.pairJ hx a _ (g.parallel _)] at e
  change covariant S T (secondForm S T ν) x ![frame T x i,frame T x j,frame T x k] ^ 2 = _
  have h (r) : project T x (frame T x r) = frame T x r := fixP (std T x r).prop
  simp only [h] at e
  exact congrArg (fun t : ℝ => t^2) e


lemma metricD (hx : x ∈ S) (hX : TangentField S T X)
    (hY : TangentField S T Y) (hZ : TangentField S T Z) :
    D S X (fun y => ⟪Y y,Z y⟫_ℝ) x =
    ⟪Y x,connection S T X Z x⟫_ℝ + ⟪Z x,connection S T X Y x⟫_ℝ := by
  rw [g.innerD hx hX hY.1 hZ.1, connection,connection,innerP (hY.2 x hx),
    innerP (hZ.2 x hx),real_inner_comm (Z x)]
  rfl

lemma connB (hx : x ∈ S) (hX : TangentField S T X) {v : E n} (hv : v ∈ T x) :
    connection S T X (B S T ν v) x = J S T ν X v x := by
  rw [J,show D S (connection S T X (P T v)) ν x = 0 by
    unfold D P
    rw [g.geodesic hx hX hv,map_zero],sub_zero]

lemma minTrace (hm : MinH S T ν) (hx : x ∈ S) : amb (P T) (B S T ν) x = 0 := by
  rw [g.traceEq hx (std T x) g.famP g.famB,← neg_eq_zero,← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) (hm x hx)
  intro i _
  unfold P
  rw [fixP (std T x i).prop]
  exact (g.formB hx (std T x i).prop (std T x i).prop).symm

lemma zeroD (hx : x ∈ S) (hX : TangentField S T X) {f : E n → ℝ} (hf : Smooth S f)
    (e : ∀ y ∈ S, f y = 0) : D S X f x = 0 :=
  (g.extD hx hX hf (b := fun _ => 0) e).trans (g.constD hx hX _)

lemma minJ (hm : MinH S T ν) (hx : x ∈ S) (hX : TangentField S T X) :
    amb (P T) (J S T ν X) x = 0 := by
  rw [g.traceEq hx (std T x) g.famP (g.famJ hX),
    ← g.zeroD hx hX (smAmb g.famP g.famB) (fun _ hy => g.minTrace hm hy),
    g.traceD hx hX (std T x) g.famP g.famB]
  apply Finset.sum_congr rfl
  intro i _
  have hv := (std T x i).prop
  rw [g.metricD hx hX (g.famP.field _) (g.famB.field _),g.connB hx hX hv,
    show connection S T X (P T (std T x i)) x = 0 from g.geodesic hx hX hv,
    inner_zero_right,add_zero]

abbrev DD (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ν : E n → E n) :=
  covariant S T (covariant S T (secondForm S T ν))

/-- Differentiate the vanishing trace a second time, keeping the direction field fixed. -/
lemma minDD (hm : MinH S T ν) (hx : x ∈ S) {u : E n} (hu : u ∈ T x)
    (b : OrthonormalBasis ι ℝ (T x)) :
    ∑ i, DD S T ν x ![u,u,b i,b i] = 0 := by
  have a := g.parallel u
  have d := g.zeroD hx a (smAmb g.famP (g.famJ a)) (fun _ hy => g.minJ hm hy a)
  rw [g.traceD hx a b g.famP (g.famJ a)] at d
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans ?_ d
  apply Finset.sum_congr rfl
  intro i _
  unfold DD
  rw [g.dd hx hu hu (b i).prop (b i).prop,neg_neg]
  exact (g.extD hx a (g.smoothC a (g.parallel _) (g.parallel _))
    (fun y hy => (g.pairJ hy a _ (g.parallel _)).symm))

lemma flipC (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) : C S T ν X Y Z x = C S T ν X Z Y x := by
  unfold C
  rw [g.extD hx hX (g.smoothH hY hZ) (b := H S ν Z Y) (fun _ hy => g.symH hy hY hZ),
    g.symH hx (g.conn hX hY) hZ,g.symH hx hY (g.conn hX hZ)]
  ring

lemma swapDD (hx : x ∈ S) {u v : E n} (hu : u ∈ T x) (hv : v ∈ T x) :
    DD S T ν x ![u,u,v,v] = DD S T ν x ![u,v,u,v] ∧
    DD S T ν x ![v,u,u,v] = DD S T ν x ![v,v,u,u] := by
  unfold DD
  rw [g.dd hx hu hu hv hv,g.dd hx hu hv hu hv,g.dd hx hv hu hu hv,g.dd hx hv hv hu hu]
  have a := g.parallel u
  have b := g.parallel v
  constructor
  · exact congrArg Neg.neg (g.extD hx a (g.smoothC a b b) (fun _ hy => g.cod hy a b b))
  · exact congrArg Neg.neg (g.extD hx b (g.smoothC a a b)
      (fun _ hy => (g.flipC hy a a b).trans (g.cod hy a b a)))


set_option maxHeartbeats 800000 in
/-- Commute the derivatives with only Y principal. This allows X to range over the
standard tangent basis used by the Laplacian. -/
lemma curvatureTerm (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (nx : ‖X x‖ = 1) (ny : ‖Y x‖ = 1) {l : ℝ} (ey : D S Y ν x = -l • Y x) :
    DD S T ν x ![X x,X x,Y x,Y x] =
    DD S T ν x ![Y x,Y x,X x,X x] + l - l * ⟪D S X ν x,D S X ν x⟫_ℝ +
      (1-l^2) * H S ν X X x := by
  have s := g.swapDD hx (hX.2 x hx) (hY.2 x hx)
  have e := g.commute hx hX hY hX hY
  dsimp only at e
  rw [g.form hx (curvMem _ _ _ _ _ _) (hY.2 x hx),
    g.form hx (hX.2 x hx) (curvMem _ _ _ _ _ _),
    g.symN hx (hY.2 x hx) (curvMem _ _ _ _ _ _)] at e
  change DD S T ν x ![X x,Y x,X x,Y x] - DD S T ν x ![Y x,X x,X x,Y x] =
    - -⟪curvature S T X Y X x,D S Y ν x⟫_ℝ -
      -⟪curvature S T X Y Y x,D S X ν x⟫_ℝ at e
  rw [s.1,← s.2,sub_eq_iff_eq_add.mp e,g.gauss hx hX hY hX,g.gauss hx hX hY hY]
  have sy := g.symH hx hX hY
  unfold H at sy ⊢
  rw [sy,ey]
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,nx,ny,real_inner_comm (Y x) (X x),
    real_inner_comm (Y x) (D S X ν x)]
  rw [show ⟪Y x,D S X ν x⟫_ℝ = -l * ⟪X x,Y x⟫_ℝ by
    rw [sy,ey,real_inner_smul_right]]
  rw [real_inner_comm (Y x) (X x)]
  ring

omit g in
lemma lapRaw (u v : E n) :
    laplacian S T (secondForm S T ν) x ![u,v] =
      ∑ k, DD S T ν x ![frame T x k,frame T x k,u,v] := rfl

lemma diagonal (hm : MinH S T ν) (hx : x ∈ S) {u : E n} (hu : u ∈ T x)
    (nu : ‖u‖ = 1) {l : ℝ} (eu : shape S T ν x u = l • u) :
    laplacian S T (secondForm S T ν) x ![u,u] =
      ((Module.finrank ℝ (T x) : ℝ) - Q S T ν x) * l := by
  have a := g.parallel u
  have e : D S (P T u) ν x = -l • P T u x := by
    change -D S (P T u) ν x = l • u at eu
    rw [neg_eq_iff_eq_neg.mp eu,neg_smul,show P T u x = u from fixP hu]
  have r (i) := g.curvatureTerm hx (g.parallel (frame T x i)) a
    (by rw [show project T x (frame T x i) = frame T x i from fixP (std T x i).prop]
        exact (std T x).orthonormal.1 i)
    (by rw [fixP hu,nu]) e
  have z := g.minTrace hm hx
  rw [g.traceEq hx (std T x) g.famP g.famB] at z
  rw [lapRaw,g.normQ hx,g.traceEq hx (std T x) g.famB g.famB]
  have k := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => r i)
  have p (i) : project T x (frame T x i) = frame T x i := fixP (std T x i).prop
  simp only [p,fixP hu,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at k
  rw [k]
  have m : ∑ i, DD S T ν x ![u,u,frame T x i,frame T x i] = 0 :=
    g.minDD hm hx hu (std T x)
  have t : ∑ i, H S ν (P T (frame T x i)) (P T (frame T x i)) x = 0 := z
  rw [m,t]
  unfold B P frame std
  ring


lemma scalarRaw (hx : x ∈ S) (f : E n → ℝ) :
    scalarLaplacian S T f x =
      ∑ i, D S (P T (frame T x i)) (D S (P T (frame T x i)) f) x := by
  unfold scalarLaplacian laplacian
  apply Finset.sum_congr rfl
  intro i _
  have k (y) (v : E n) : project T y (project T y v) = project T y v := fixP (memP _ _ _)
  unfold covariant
  simp only [Fin.cons_zero,Fin.cons_succ,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,k]
  let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
  rw [Fintype.sum_unique]
  have h : frame T x i ∈ T x := (std T x i).prop
  simp only [show (default : Fin (0+1)) = 0 from rfl, Function.update_self,Fin.cons_zero,
    g.geodesic hx (g.parallel (frame T x i)) h,map_zero,sub_zero]
  rfl

lemma firstQ (hx : x ∈ S) (hX : TangentField S T X) :
    D S X (Q S T ν) x = (2 : ℝ) • amb (B S T ν) (J S T ν X) x := by
  rw [← g.extD hx hX (smAmb g.famB g.famB) (b := Q S T ν)
    (fun _ hy => (g.normQ hy).symm),
    g.traceD hx hX (std T x) g.famB g.famB,
    g.traceEq hx (std T x) g.famB (g.famJ hX),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [g.metricD hx hX (g.famB.field _) (g.famB.field _),g.connB hx hX (std T x i).prop,
    two_smul]

omit g in
lemma eigenB {u : E n} {l : ℝ} (eu : shape S T ν x u = l • u) :
    B S T ν u x = -l • u := by
  change -B S T ν u x = _ at eu
  rw [neg_eq_iff_eq_neg.mp eu,neg_smul]

/-- Differentiate the pairing of B and J along a projected tangent vector.
At the base point the connection term on the projected argument vanishes. -/
lemma diffPair (hx : x ∈ S) {u v : E n} (hu : u ∈ T x) (hv : v ∈ T x)
    {l : ℝ} (eu : shape S T ν x u = l • u) :
    D S (P T v) (fun y => ⟪B S T ν u y,J S T ν (P T v) u y⟫_ℝ) x =
    l * DD S T ν x ![v,v,u,u] +
      ⟪J S T ν (P T v) u x,J S T ν (P T v) u x⟫_ℝ := by
  have a := g.parallel v
  have b := g.parallel u
  have j := g.fieldJ a u
  have e := g.extD hx a (g.smoothC a b b)
    (b := fun y => ⟪project T y u,J S T ν (P T v) u y⟫_ℝ)
    (fun _ hy => (g.pairJ hy a u b).symm)
  rw [g.metricD hx a b j,g.geodesic hx a hu,inner_zero_right,add_zero,fixP hu] at e
  unfold DD P
  rw [g.dd hx hv hv hu hu,e,g.metricD hx a (g.famB.field u) j,g.connB hx a hu,
    eigenB eu,real_inner_smul_left,neg_mul,mul_neg]

lemma secondQ (hx : x ∈ S) {v : E n} (hv : v ∈ T x)
    (b : OrthonormalBasis ι ℝ (T x)) (l : ι → ℝ)
    (e : ∀ i, shape S T ν x (b i) = l i • (b i : E n)) :
    (1/2 : ℝ) * D S (P T v) (D S (P T v) (Q S T ν)) x =
      (∑ i, l i * DD S T ν x ![v,v,b i,b i]) + amb (J S T ν (P T v)) (J S T ν (P T v)) x := by
  have a : TangentField S T (P T v) := g.parallel v
  have j := g.famJ a
  have s := smAmb g.famB j
  have c := smoothConst (S := S) (2 : ℝ)
  rw [← g.extD hx a (c.smulS s) (b := D S (P T v) (Q S T ν))
      (fun _ hy => (g.firstQ hy a).symm),
    g.smulD hx a c s,g.constD hx a,zero_smul,add_zero,smul_eq_mul,
    ← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul,
    g.traceD hx a b g.famB j,g.traceEq hx b j j,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => g.diffPair hx (b i).prop hv (e i))


lemma eigenframe (hx : x ∈ S) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ (T x))) ℝ (T x))
      (l : Fin (Module.finrank ℝ (T x)) → ℝ),
      ∀ i, shape S T ν x (b i) = l i • (b i : E n) := by
  let L := (g.famB.linear x hx).mk' _
  let A : T x →ₗ[ℝ] T x := ((-L).comp (T x).subtype).codRestrict (T x)
    (fun v => (T x).neg_mem ((g.famB.field v).2 x hx))
  have h : A.IsSymmetric := by
    intro u v
    change ⟪-B S T ν u x,(v : E n)⟫_ℝ = ⟪(u : E n),-B S T ν v x⟫_ℝ
    simp only [inner_neg_left,inner_neg_right,B,D,P,fixP u.prop,fixP v.prop]
    rw [real_inner_comm (v : E n),g.symN hx v.prop u.prop]
  exact ⟨h.eigenvectorBasis rfl,h.eigenvalues rfl,
    fun i => congrArg (fun v : T x => (v : E n)) (h.apply_eigenvectorBasis rfl i)⟩

lemma sumSquares (hx : x ∈ S) (b : OrthonormalBasis ι ℝ (T x)) (l : ι → ℝ)
    (e : ∀ i, shape S T ν x (b i) = l i • (b i : E n)) :
    Q S T ν x = ∑ i, l i ^ 2 := by
  rw [g.normQ hx,g.traceEq hx b g.famB g.famB]
  apply Finset.sum_congr rfl
  intro i _
  have h : ‖(b i : E n)‖ = 1 := b.orthonormal.1 i
  rw [eigenB (e i),real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,h]
  ring

lemma sumEigen (hm : MinH S T ν) (hx : x ∈ S) (b : OrthonormalBasis ι ℝ (T x)) (l : ι → ℝ)
    (e : ∀ i, shape S T ν x (b i) = l i • (b i : E n)) :
    ∑ i, l i = 0 := by
  have z := g.minTrace hm hx
  rw [g.traceEq hx b g.famP g.famB] at z
  rw [← neg_eq_zero,← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) z
  intro i _
  have h : ‖(b i : E n)‖ = 1 := b.orthonormal.1 i
  rw [eigenB (e i),show P T (b i) x = b i from fixP (b i).prop,
    real_inner_smul_right,real_inner_self_eq_norm_sq,h]
  ring

lemma scalarSimons (hm : MinH S T ν) (hx : x ∈ S) :
    (1/2 : ℝ) * scalarLaplacian S T (Q S T ν) x =
    tensorNorm T (covariant S T (secondForm S T ν)) x ^ 2 +
      (Module.finrank ℝ (T x) : ℝ) * Q S T ν x - Q S T ν x ^ 2 := by
  obtain ⟨b,l,e⟩ := g.eigenframe hx
  rw [g.scalarRaw hx,Finset.mul_sum,g.gradQ hx]
  have k (i) : frame T x i ∈ T x := (std T x i).prop
  simp_rw [g.secondQ hx (k _) b l e]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have d (i) : (∑ j, DD S T ν x ![frame T x j,frame T x j,b i,b i]) =
      ((Module.finrank ℝ (T x) : ℝ) - Q S T ν x) * l i :=
    g.diagonal hm hx (b i).prop (b.orthonormal.1 i) (e i)
  simp_rw [d,show ∀ a c : ℝ, a * (c * a) = c * a ^ 2 by intros; ring]
  rw [← Finset.mul_sum,← g.sumSquares hx b l e]
  ring


omit g in
lemma principalSum {d : ℕ} (l : Fin d → ℝ) (z : ∑ i, l i = 0) (i : Fin d) :
    (∑ k ∈ Finset.univ.erase i, (l i - l k) * (1 + l k * l i)) =
      ((d : ℝ) - ∑ k, l k ^ 2) * l i := by
  have e (k) : (l i - l k) * (1 + l k * l i) =
      l i + (l i ^ 2 - 1) * l k - l k ^ 2 * l i := by ring
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),sub_self,zero_mul,sub_zero]
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,z,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma rankT (hx : x ∈ S) : Module.finrank ℝ (T x) = n - 2 := by
  obtain ⟨p,a,rfl,_,i,r,_⟩ := g.patch hx
  rw [← r,LinearMap.finrank_range_of_inj (f := (fderiv ℝ p a).toLinearMap) i]
  simp [E]

end A056.SmoothLink.Geo

namespace A056.SmoothLink
open Geo

theorem simonsIdentity : SimonsIdentities := by
  intro m S T ν h k
  dsimp only
  intro hm x hx
  have g := linkGeo h k
  have r : (Module.finrank ℝ (T x) : ℝ) = (m : ℝ) - 1 := by
    rw [g.rankT hx,show m + 1 - 2 = m - 1 by omega,Nat.cast_sub h.1,Nat.cast_one]
  constructor
  · intro b l e i
    have a := g.diagonal hm hx (b i).prop (b.orthonormal.1 i) (e i)
    have s := principalSum l (g.sumEigen hm hx b l e) i
    rw [r] at a
    rw [Nat.cast_sub h.1,Nat.cast_one,← g.sumSquares hx b l e] at s
    exact ⟨a.trans s.symm,s⟩
  · have c := g.scalarSimons hm hx
    rw [r] at c
    exact c

end A056.SmoothLink

