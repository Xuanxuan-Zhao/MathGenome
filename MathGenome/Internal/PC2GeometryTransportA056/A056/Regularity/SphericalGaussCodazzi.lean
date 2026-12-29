import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SphericalGaussCodazzi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

noncomputable section
open scoped InnerProductSpace ContDiff Topology
open Filter Set
namespace A056.SmoothLink

variable {n : ℕ} {S : Set (E n)} {T : E n → Submodule ℝ (E n)}
  {ν X Y Z W : E n → E n} {x : E n}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}

def D (S : Set (E n)) (X : E n → E n) (f : E n → F) (x : E n) :=
  fderivWithin ℝ f S x (X x)

lemma Smooth.diff (hf : Smooth S f) (hx : x ∈ S) :
    HasFDerivWithinAt f (fderivWithin ℝ f S x) S x := by
  obtain ⟨g,h,e⟩ := hf x hx
  exact (show DifferentiableWithinAt ℝ f S x from
    ⟨_, (h.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      e (e.eq_of_nhdsWithin hx)⟩).hasFDerivWithinAt

lemma Smooth.congrS (hf : Smooth S f) {b : E n → F} (e : ∀ y ∈ S, b y = f y) :
    Smooth S b := by
  intro y hy
  obtain ⟨g,h,a⟩ := hf y hy
  exact ⟨g,h,EventuallyEq.trans (eventually_nhdsWithin_of_forall e) a⟩

lemma Smooth.subS (hf : Smooth S f) {b : E n → F} (hb : Smooth S b) :
    Smooth S (fun y => f y - b y) := by
  intro y hy
  obtain ⟨g,h,a⟩ := hf y hy
  obtain ⟨k,j,c⟩ := hb y hy
  exact ⟨_, h.sub j, a.sub c⟩

lemma Smooth.innerS (hX : Smooth S X) (hY : Smooth S Y) :
    Smooth S (fun y => ⟪X y,Y y⟫_ℝ) := by
  intro y hy
  obtain ⟨g,h,a⟩ := hX y hy
  obtain ⟨k,j,c⟩ := hY y hy
  exact ⟨_, h.inner ℝ j, by filter_upwards [a,c] with z u v using congrArg₂ _ u v⟩

lemma Smooth.smulS {a : E n → ℝ} (ha : Smooth S a) (hf : Smooth S f) :
    Smooth S (fun y => a y • f y) := by
  intro y hy
  obtain ⟨g,h,e⟩ := ha y hy
  obtain ⟨k,j,c⟩ := hf y hy
  exact ⟨_, h.smul j, by filter_upwards [e,c] with z u v using congrArg₂ _ u v⟩

lemma smoothId : Smooth S (fun y => y) :=
  fun _ _ => ⟨_,contDiffAt_id,EventuallyEq.rfl⟩

lemma smoothConst (v : F) : Smooth S (fun _ => v) :=
  fun _ _ => ⟨_,contDiffAt_const,EventuallyEq.rfl⟩

structure Geo (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ν : E n → E n) : Prop where
  chart : Embedded (n-2) S T
  dim : 2 ≤ n
  unit : ∀ x ∈ S, ‖x‖ = 1
  normal : UnitNormal S T ν
  perp : ∀ x ∈ S, ⟪ν x,x⟫_ℝ = 0

namespace Geo
variable (g : Geo S T ν)
include g

lemma patch (hx : x ∈ S) :
    ∃ (p : E (n-2) → E n) (a : E (n-2)), p a = x ∧ ContDiffAt ℝ ∞ p a ∧
    Function.Injective (fderiv ℝ p a) ∧ (fderiv ℝ p a).range = T x ∧
    ∀ᶠ b in 𝓝 a, p b ∈ S ∧ (fderiv ℝ p b).range = T (p b) := by
  obtain ⟨U,O,p,hu,_,ho,e,_,hp,r⟩ := g.chart x hx
  obtain ⟨a,ha,rfl⟩ := (show x ∈ p '' U by rw [e]; exact ⟨hx,ho⟩)
  refine ⟨p,a,rfl,hp.contDiffAt (hu.mem_nhds ha),(r a ha).1,(r a ha).2,?_⟩
  filter_upwards [hu.mem_nhds ha] with b hb
  exact ⟨(show p b ∈ S ∩ O by rw [← e]; exact ⟨b,hb,rfl⟩).1,(r b hb).2⟩

lemma unique (hx : x ∈ S) {v : E n} (hv : v ∈ T x)
    {L M : E n →L[ℝ] F} (h : HasFDerivWithinAt f L S x)
    (k : HasFDerivWithinAt f M S x) : L v = M v := by
  obtain ⟨p,a,rfl,hp,_,r,e⟩ := g.patch hx
  rw [← r] at hv
  obtain ⟨u,rfl⟩ := hv
  have d := (hp.differentiableAt (by simp)).hasFDerivAt
  have i := e.mono fun _ b => b.1
  exact DFunLike.congr_fun ((h.comp_hasFDerivAt a d i).unique (k.comp_hasFDerivAt a d i)) u

lemma evalD (hx : x ∈ S) (hX : TangentField S T X)
    {L : E n →L[ℝ] F} (h : HasFDerivWithinAt f L S x) :
    D S X f x = L (X x) :=
  g.unique hx (hX.2 x hx) h.differentiableWithinAt.hasFDerivWithinAt h

lemma extD (hx : x ∈ S) (hX : TangentField S T X) (hf : Smooth S f)
    {b : E n → F} (e : ∀ y ∈ S, f y = b y) :
    D S X f x = D S X b x :=
  g.unique hx (hX.2 x hx) ((hf.diff hx).congr (fun y hy => (e y hy).symm) (e x hx).symm)
    ((hf.congrS fun y hy => (e y hy).symm).diff hx)

lemma innerD (hx : x ∈ S) (hX : TangentField S T X) (hY : Smooth S Y) (hZ : Smooth S Z) :
    D S X (fun y => ⟪Y y,Z y⟫_ℝ) x = ⟪Y x,D S X Z x⟫_ℝ + ⟪D S X Y x,Z x⟫_ℝ :=
  (g.evalD hx hX ((hY.diff hx).inner ℝ (hZ.diff hx))).trans (fderivInnerCLM_apply ℝ _ _)

lemma constD (hx : x ∈ S) (hX : TangentField S T X) (v : F) :
    D S X (fun _ => v) x = 0 :=
  g.evalD hx hX (hasFDerivWithinAt_const v x S)

lemma idD (hx : x ∈ S) (hX : TangentField S T X) :
    D S X (fun y => y) x = X x :=
  g.evalD hx hX (hasFDerivWithinAt_id x S)

lemma subD (hx : x ∈ S) (hX : TangentField S T X) {b : E n → F}
    (hf : Smooth S f) (hb : Smooth S b) :
    D S X (fun y => f y - b y) x = D S X f x - D S X b x :=
  g.evalD hx hX ((hf.diff hx).sub (hb.diff hx))

lemma smulD (hx : x ∈ S) (hX : TangentField S T X) {a : E n → ℝ}
    (ha : Smooth S a) (hf : Smooth S f) :
    D S X (fun y => a y • f y) x = a x • D S X f x + D S X a x • f x :=
  g.evalD hx hX ((ha.diff hx).smul (hf.diff hx))

lemma localD (_hx : x ∈ S) (hX : TangentField S T X) {b : E n → F}
    (hb : ContDiffAt ℝ ∞ b x) (e : f =ᶠ[𝓝[S] x] b) :
    D S X f =ᶠ[𝓝[S] x] fun y => fderiv ℝ b y (X y) := by
  have a : ∀ᶠ y in 𝓝[S] x, f =ᶠ[𝓝[S] y] b := eventually_eventually_nhdsWithin.mpr e
  have d := (hb.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [a, self_mem_nhdsWithin,d.filter_mono nhdsWithin_le_nhds] with y ey hy dy
  exact g.evalD hy hX ((dy.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
    ey (ey.eq_of_nhdsWithin hy))

lemma smoothD (hX : TangentField S T X) (hf : Smooth S f) : Smooth S (D S X f) := by
  intro y hy
  obtain ⟨b,hb,e⟩ := hf y hy
  obtain ⟨a,ha,c⟩ := hX.1 y hy
  refine ⟨_, (hb.fderiv_right (m := ∞) (by simp)).clm_apply ha, ?_⟩
  filter_upwards [g.localD hy hX hb e,c] with z u v
  exact u.trans (congrArg _ v)

lemma radial (hx : x ∈ S) : x ∈ (T x)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  have h : HasFDerivWithinAt (fun y : E n => ⟪y,y⟫_ℝ) (0 : E n →L[ℝ] ℝ) S x := by
    apply (hasFDerivWithinAt_const (1 : ℝ) x S).congr
    · intro y hy
      simp [g.unit y hy]
    · simp [g.unit x hx]
  have d := hasFDerivWithinAt_id (𝕜 := ℝ) x S
  have a := g.unique hx hv (d.inner ℝ d) h
  simp [fderivInnerCLM_apply,real_inner_comm x v] at a
  rw [real_inner_comm,a]

lemma normN (hx : x ∈ S) : ‖ν x‖ = 1 := (g.normal.2 x hx).1
lemma normalMem (hx : x ∈ S) : ν x ∈ (T x)ᗮ := (g.normal.2 x hx).2

lemma proj (hx : x ∈ S) (v : E n) :
    project T x v = v - ⟪v,x⟫_ℝ • x - ⟪v,ν x⟫_ℝ • ν x := by
  obtain ⟨p,a,rfl,_,i,r,_⟩ := g.patch hx
  generalize hpa : p a = z at *
  have hdim := (T z).finrank_add_finrank_orthogonal
  have hr : Module.finrank ℝ (T z) = n - 2 := by
    rw [← r, LinearMap.finrank_range_of_inj (f := (fderiv ℝ p a).toLinearMap) i]
    simp [E]
  have ho : Orthonormal ℝ ![z,ν z] := by
    rw [orthonormal_iff_ite]
    intro j k
    fin_cases j <;> fin_cases k <;>
      simp [g.unit z hx,g.normN hx,g.perp z hx,real_inner_comm (ν z) z]
  have hs : Submodule.span ℝ (Set.range ![z,ν z]) = (T z)ᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      fin_cases j
      · exact g.radial hx
      · exact g.normalMem hx
    rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_fin]
    rw [hr,finrank_euclideanSpace_fin] at hdim
    have := g.dim
    omega
  have hm := (T z).sub_starProjection_mem_orthogonal v
  have er : Set.range ![z,ν z] = {z,ν z} := by simp [Matrix.range_cons, Set.pair_comm]
  rw [← hs, er, Submodule.mem_span_pair] at hm
  obtain ⟨b,c,hbc⟩ := hm
  have ht := (T z).starProjection_apply_mem v
  have hb := congrArg (fun w => ⟪w,z⟫_ℝ) hbc
  have hc := congrArg (fun w => ⟪w,ν z⟫_ℝ) hbc
  simp [inner_add_left,inner_sub_left,real_inner_smul_left,
    g.unit z hx,g.normN hx,g.perp z hx,real_inner_comm (ν z) z,
    (Submodule.mem_orthogonal _ _).mp (g.radial hx) _ ht,
    (Submodule.mem_orthogonal _ _).mp (g.normalMem hx) _ ht] at hb hc
  rw [hb,hc] at hbc
  unfold project
  rw [← sub_add_eq_sub_sub, hbc, sub_sub_cancel]

omit g in
lemma fixP {v : E n} (hv : v ∈ T x) : project T x v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

omit g in
lemma memP (T : E n → Submodule ℝ (E n)) (y v : E n) : project T y v ∈ T y :=
  (T y).starProjection_apply_mem v

lemma projected (hY : Smooth S Y) :
    TangentField S T (fun y => project T y (Y y)) :=
  ⟨((hY.subS ((hY.innerS smoothId).smulS smoothId)).subS
    ((hY.innerS g.normal.1).smulS g.normal.1)).congrS (fun _ hy => g.proj hy _),
    fun _ _ => memP _ _ _⟩

lemma parallel (v : E n) : TangentField S T (fun y => project T y v) :=
  g.projected (smoothConst v)

lemma conn (hX : TangentField S T X) (hY : TangentField S T Y) :
    TangentField S T (connection S T X Y) := g.projected (g.smoothD hX hY.1)

lemma orthN (hx : x ∈ S) (hX : TangentField S T X) : ⟪X x,ν x⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (g.normalMem hx) _ (hX.2 x hx)
lemma orthR (hx : x ∈ S) (hX : TangentField S T X) : ⟪X x,x⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (g.radial hx) _ (hX.2 x hx)

lemma zeroInner (hx : x ∈ S) (hX : TangentField S T X)
    (hY : Smooth S Y) (hZ : Smooth S Z) (h : ∀ y ∈ S, ⟪Y y,Z y⟫_ℝ = 0) :
    ⟪D S X Y x,Z x⟫_ℝ = -⟪Y x,D S X Z x⟫_ℝ := by
  have a := g.extD hx hX (hY.innerS hZ) (b := fun _ => 0) h
  rw [g.innerD hx hX hY hZ,g.constD hx hX] at a
  exact eq_neg_of_add_eq_zero_right a

lemma dN (hX : TangentField S T X) : TangentField S T (D S X ν) := by
  refine ⟨g.smoothD hX g.normal.1, fun y hy => (fix_iff y hy)⟩
  where
    fix_iff (y : E n) (hy : y ∈ S) : D S X ν y ∈ T y := by
      have a := g.extD hy hX (g.normal.1.innerS g.normal.1) (b := fun _ => 1)
        (fun z hz => by simp [g.normN hz])
      rw [g.innerD hy hX g.normal.1 g.normal.1,g.constD hy hX,real_inner_comm (D S X ν y)] at a
      have b := g.zeroInner hy hX g.normal.1 smoothId g.perp
      rw [g.idD hy hX,real_inner_comm (X y),g.orthN hy hX,neg_zero] at b
      have c : ⟪D S X ν y,ν y⟫_ℝ = 0 := by linarith
      apply Submodule.starProjection_eq_self_iff.mp
      change project T y _ = _
      rw [g.proj hy,b,c,zero_smul,zero_smul,sub_zero,sub_zero]

lemma symN (hx : x ∈ S) {u v : E n} (hu : u ∈ T x) (hv : v ∈ T x) :
    ⟪u,fderivWithin ℝ ν S x v⟫_ℝ = ⟪v,fderivWithin ℝ ν S x u⟫_ℝ := by
  obtain ⟨p,a,rfl,hp,_,r,e⟩ := g.patch hx
  rw [← r] at hu hv
  obtain ⟨b,rfl⟩ := hu
  obtain ⟨c,rfl⟩ := hv
  have d := (hp.differentiableAt (by simp)).hasFDerivAt
  have j := (g.normal.1.diff hx).comp_hasFDerivAt a d (e.mono fun _ h => h.1)
  have aux (b c : E (n-2)) :
      ⟪fderiv ℝ p a b,fderivWithin ℝ ν S (p a) (fderiv ℝ p a c)⟫_ℝ +
      ⟪fderiv ℝ (fderiv ℝ p) a c b,ν (p a)⟫_ℝ = 0 := by
    have k := ((hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have l := (k.clm_apply (hasFDerivAt_const b a)).inner ℝ j
    have eq : (fun t => ⟪fderiv ℝ p t b,ν (p t)⟫_ℝ) =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [e] with t ht
      apply (Submodule.mem_orthogonal _ _).mp (g.normalMem ht.1)
      rw [← ht.2]
      exact ⟨b,rfl⟩
    have u := DFunLike.congr_fun (l.unique ((hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq eq)) c
    simpa [fderivInnerCLM_apply] using u
  have t := aux b c
  rw [hp.isSymmSndFDerivAt (by simp) c b] at t
  exact add_right_cancel (t.trans (aux c b).symm)

lemma secondD (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    {b : E n → F} (hb : ContDiffAt ℝ ∞ b x) (e : f =ᶠ[𝓝[S] x] b) :
    D S X (D S Y f) x =
      fderiv ℝ b x (D S X Y x) + fderiv ℝ (fderiv ℝ b) x (X x) (Y x) := by
  have a := g.localD hx hY hb e
  have k := ((hb.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  exact g.evalD hx hX ((k.hasFDerivWithinAt.clm_apply (hY.1.diff hx)).congr_of_eventuallyEq
    a (a.eq_of_nhdsWithin hx))

/-- The pairing with the normal derivative, the negative of the second form. -/
def H (S : Set (E n)) (ν Y Z : E n → E n) (x : E n) :=
  ⟪Z x,D S Y ν x⟫_ℝ

lemma smoothH (hY : TangentField S T Y) (hZ : TangentField S T Z) :
    Smooth S (H S ν Y Z) := hZ.1.innerS (g.dN hY).1

lemma symH (hx : x ∈ S) (hY : TangentField S T Y) (hZ : TangentField S T Z) :
    H S ν Y Z x = H S ν Z Y x := g.symN hx (hZ.2 x hx) (hY.2 x hx)

lemma normalD (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y) :
    ⟪D S X Y x,ν x⟫_ℝ = -H S ν X Y x :=
  g.zeroInner hx hX hY.1 g.normal.1 (fun _ hy => g.orthN hy hY)

lemma radialD (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y) :
    ⟪D S X Y x,x⟫_ℝ = -⟪Y x,X x⟫_ℝ := by
  have e := g.zeroInner hx hX hY.1 smoothId (fun _ hy => g.orthR hy hY)
  rwa [g.idD hx hX] at e

lemma form (hx : x ∈ S) {u v : E n} (hu : u ∈ T x) (hv : v ∈ T x) :
    secondForm S T ν x ![u,v] = -⟪v,fderivWithin ℝ ν S x u⟫_ℝ := by
  have e := g.normalD hx (g.parallel u) (g.parallel v)
  unfold H D at e
  simp only [fixP hu,fixP hv] at e
  change ⟪fderivWithin ℝ (fun y => project T y v) S x (project T x u),ν x⟫_ℝ = _
  rwa [fixP hu]

lemma splitD (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y) :
    connection S T X Y x = D S X Y x - (-⟪Y x,X x⟫_ℝ) • x - (-H S ν X Y x) • ν x := by
  change project T x (D S X Y x) = _
  rw [g.proj hx,g.normalD hx hX hY,g.radialD hx hX hY]

lemma torsion (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y) :
    bracket S X Y x = connection S T X Y x - connection S T Y X x := by
  change D S X Y x - D S Y X x = _
  rw [g.splitD hx hX hY,g.splitD hx hY hX,g.symH hx hX hY,real_inner_comm (Y x)]
  abel

lemma br (hX : TangentField S T X) (hY : TangentField S T Y) :
    TangentField S T (bracket S X Y) := by
  refine ⟨(g.smoothD hX hY.1).subS (g.smoothD hY hX.1),fun y hy => ?_⟩
  rw [g.torsion hy hX hY]
  exact (T y).sub_mem ((g.conn hX hY).2 y hy) ((g.conn hY hX).2 y hy)

lemma flat (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hf : Smooth S f) :
    D S X (D S Y f) x - D S Y (D S X f) x = D S (bracket S X Y) f x := by
  obtain ⟨b,hb,e⟩ := hf x hx
  rw [g.secondD hx hX hY hb e,g.secondD hx hY hX hb e,
    hb.isSymmSndFDerivAt (by simp) (X x) (Y x),add_sub_add_right_eq_sub,
    (g.localD hx (g.br hX hY) hb e).eq_of_nhdsWithin hx]
  exact (map_sub _ _ _).symm

omit g in
lemma projZero {u : E n} (hu : u ∈ (T x)ᗮ) :
    project T x u = 0 := by
  simpa [project] using Submodule.starProjection_orthogonal_apply_eq_zero hu

lemma gaussStep (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) :
    connection S T X (connection S T Y Z) x =
      project T x (D S X (D S Y Z) x) + ⟪Z x,Y x⟫_ℝ • X x + H S ν Y Z x • D S X ν x := by
  have a := (smoothConst (S := S) (0 : ℝ)).subS (hZ.1.innerS hY.1)
  have b := (smoothConst (S := S) (0 : ℝ)).subS (g.smoothH hY hZ)
  change project T x (D S X (connection S T Y Z) x) = _
  rw [g.extD hx hX (g.conn hY hZ).1 (b := fun y => D S Y Z y -
    (0 - ⟪Z y,Y y⟫_ℝ) • y - (0 - H S ν Y Z y) • ν y)
    (fun y hy => by simpa only [zero_sub] using g.splitD hy hY hZ),
    g.subD hx hX ((g.smoothD hY hZ.1).subS (a.smulS smoothId)) (b.smulS g.normal.1),
    g.subD hx hX (g.smoothD hY hZ.1) (a.smulS smoothId),
    g.smulD hx hX a smoothId,g.smulD hx hX b g.normal.1,g.idD hx hX]
  simp only [map_neg,map_sub,map_add,map_smul,fixP (hX.2 x hx),fixP ((g.dN hX).2 x hx),
    projZero (g.radial hx),projZero (g.normalMem hx),smul_zero,add_zero,
    zero_sub,neg_smul,sub_neg_eq_add]

lemma gauss (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) :
    curvature S T X Y Z x = H S ν Y Z x • D S X ν x - H S ν X Z x • D S Y ν x +
      ⟪Z x,Y x⟫_ℝ • X x - ⟪Z x,X x⟫_ℝ • Y x := by
  unfold curvature
  rw [g.gaussStep hx hX hY hZ,g.gaussStep hx hY hX hZ]
  change _ - project T x (D S (bracket S X Y) Z x) = _
  rw [← g.flat hx hX hY hZ.1,map_sub]
  abel

lemma geodesic (hx : x ∈ S) (hX : TangentField S T X) {v : E n} (hv : v ∈ T x) :
    connection S T X (fun y => project T y v) x = 0 := by
  have a := (smoothConst (S := S) v).innerS smoothId
  have b := (smoothConst (S := S) v).innerS g.normal.1
  change project T x (D S X (fun y => project T y v) x) = _
  rw [g.extD hx hX (g.parallel v).1 (b := fun y => v - ⟪v,y⟫_ℝ • y - ⟪v,ν y⟫_ℝ • ν y)
      (fun y hy => g.proj hy _),
    g.subD hx hX ((smoothConst v).subS (a.smulS smoothId)) (b.smulS g.normal.1),
    g.subD hx hX (smoothConst v) (a.smulS smoothId),
    g.smulD hx hX a smoothId,g.smulD hx hX b g.normal.1,g.constD hx hX]
  simp only [(Submodule.mem_orthogonal _ _).mp (g.radial hx) _ hv,
    (Submodule.mem_orthogonal _ _).mp (g.normalMem hx) _ hv,zero_smul,zero_add,
    map_sub,map_smul,map_zero,projZero (g.radial hx),projZero (g.normalMem hx),smul_zero,sub_zero]

/-- Covariant derivative of the pairing H, evaluated on fields. -/
def C (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (ν X Y Z : E n → E n) (x : E n) :=
  D S X (H S ν Y Z) x - H S ν (connection S T X Y) Z x - H S ν Y (connection S T X Z) x

lemma expandC (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) :
    C S T ν X Y Z x = ⟪Z x,D S X (D S Y ν) x⟫_ℝ - H S ν (connection S T X Y) Z x := by
  have e : ⟪connection S T X Z x,D S Y ν x⟫_ℝ = ⟪D S X Z x,D S Y ν x⟫_ℝ := by
    rw [g.splitD hx hX hZ,inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm (D S Y ν x) x,real_inner_comm (D S Y ν x) (ν x),
      g.orthN hx (g.dN hY),g.orthR hx (g.dN hY)]
    ring
  unfold C H
  rw [g.innerD hx hX hZ.1 (g.dN hY).1,e]
  ring

lemma cod (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) :
    C S T ν X Y Z x = C S T ν Y X Z x := by
  rw [g.expandC hx hX hY hZ,g.expandC hx hY hX hZ]
  have e := congrArg (fun v => ⟪Z x,v⟫_ℝ) (g.flat hx hX hY g.normal.1)
  change ⟪Z x,_ - _⟫_ℝ = ⟪Z x,fderivWithin ℝ ν S x (bracket S X Y x)⟫_ℝ at e
  rw [g.torsion hx hX hY,map_sub,inner_sub_right,inner_sub_right] at e
  unfold H
  unfold D at *
  linarith

lemma formulaC (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) {b : E n → E n} (hb : ContDiffAt ℝ ∞ b x)
    (e : ν =ᶠ[𝓝[S] x] b) :
    C S T ν X Y Z x = ⟪Z x,
      fderiv ℝ b x ((-⟪Y x,X x⟫_ℝ) • x + (-H S ν X Y x) • ν x) +
        fderiv ℝ (fderiv ℝ b) x (X x) (Y x)⟫_ℝ := by
  rw [g.expandC hx hX hY hZ,g.secondD hx hX hY hb e]
  change _ - ⟪Z x,D S (connection S T X Y) ν x⟫_ℝ = _
  rw [(g.localD hx (g.conn hX hY) hb e).eq_of_nhdsWithin hx,g.splitD hx hX hY,
    ← inner_sub_right,map_sub,map_sub,map_add]
  congr 1
  abel

lemma sameC (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) {A B L : E n → E n}
    (ha : TangentField S T A) (hb : TangentField S T B) (hl : TangentField S T L)
    (ea : X x = A x) (eb : Y x = B x) (el : Z x = L x) :
    C S T ν X Y Z x = C S T ν A B L x := by
  obtain ⟨b,h,e⟩ := g.normal.1 x hx
  rw [g.formulaC hx hX hY hZ h e,g.formulaC hx ha hb hl h e]
  unfold H D
  rw [ea,eb,el]

lemma smoothC (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) : Smooth S (C S T ν X Y Z) :=
  ((g.smoothD hX (g.smoothH hY hZ)).subS (g.smoothH (g.conn hX hY) hZ)).subS
    (g.smoothH hY (g.conn hX hZ))

lemma negD (hx : x ∈ S) (hX : TangentField S T X) (hf : Smooth S f) :
    D S X (fun y => -f y) x = -D S X f x :=
  g.evalD hx hX (hf.diff hx).neg


omit g in
lemma smoothNeg (hf : Smooth S f) : Smooth S (fun y => -f y) :=
  ((smoothConst (0 : F)).subS hf).congrS fun _ _ => (zero_sub _).symm

omit g in
lemma covRaw (x u v w : E n) :
    covariant S T (secondForm S T ν) x ![u,v,w] =
      D S (fun y => project T y u)
        (fun y => secondForm S T ν y ![project T y v,project T y w]) x -
      (secondForm S T ν x ![connection S T (fun y => project T y u) (fun y => project T y v) x,project T x w] +
       secondForm S T ν x ![project T x v,connection S T (fun y => project T y u) (fun y => project T y w) x]) := by
  unfold covariant D
  dsimp only
  rw [Fin.sum_univ_two]
  congr 2

lemma cov (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) :
    covariant S T (secondForm S T ν) x ![X x,Y x,Z x] = -C S T ν X Y Z x := by
  have a := g.parallel (X x)
  have b := g.parallel (Y x)
  have c := g.parallel (Z x)
  rw [covRaw,g.sameC hx hX hY hZ a b c (fixP (hX.2 x hx)).symm
    (fixP (hY.2 x hx)).symm (fixP (hZ.2 x hx)).symm]
  have e := g.extD hx a (smoothNeg (g.smoothH b c))
    (b := fun y => secondForm S T ν y ![project T y (Y x),project T y (Z x)])
    (fun y hy => (g.form hy (b.2 y hy) (c.2 y hy)).symm)
  rw [← e,g.negD hx a (g.smoothH b c),g.form hx ((g.conn a b).2 x hx) (c.2 x hx),
    g.form hx (b.2 x hx) ((g.conn a c).2 x hx)]
  unfold C H D
  ring

omit g in
lemma ddRaw (x u v w z : E n) (h : E n → (Fin 3 → E n) → ℝ) :
    covariant S T h x ![u,v,w,z] =
      D S (fun y => project T y u)
        (fun y => h y ![project T y v,project T y w,project T y z]) x -
      (h x ![connection S T (fun y => project T y u) (fun y => project T y v) x,project T x w,project T x z] +
       h x ![project T x v,connection S T (fun y => project T y u) (fun y => project T y w) x,project T x z] +
       h x ![project T x v,project T x w,connection S T (fun y => project T y u) (fun y => project T y z) x]) := by
  unfold covariant D
  dsimp only
  rw [Fin.sum_univ_three]
  congr 2
  · congr 1
    funext y
    congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

lemma zeroC (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) (e : X x = 0 ∨ Y x = 0 ∨ Z x = 0) :
    C S T ν X Y Z x = 0 := by
  obtain ⟨b,h,k⟩ := g.normal.1 x hx
  rw [g.formulaC hx hX hY hZ h k]
  rcases e with e|e|e <;> simp [H,D,e]

lemma dd (hx : x ∈ S) {u v w z : E n} (_hu : u ∈ T x) (hv : v ∈ T x)
    (hw : w ∈ T x) (hz : z ∈ T x) :
    covariant S T (covariant S T (secondForm S T ν)) x ![u,v,w,z] =
      -D S (fun y => project T y u) (C S T ν (fun y => project T y v)
        (fun y => project T y w) (fun y => project T y z)) x := by
  have a := g.parallel u
  have b := g.parallel v
  have c := g.parallel w
  have d := g.parallel z
  have e := g.extD hx a (smoothNeg (g.smoothC b c d))
    (b := fun y => covariant S T (secondForm S T ν) y ![project T y v,project T y w,project T y z])
    (fun y hy => (g.cov hy b c d).symm)
  rw [ddRaw,← e,g.negD hx a (g.smoothC b c d),g.cov hx (g.conn a b) c d,
    g.cov hx b (g.conn a c) d,g.cov hx b c (g.conn a d),
    g.zeroC hx (g.conn a b) c d (.inl (g.geodesic hx a hv)),
    g.zeroC hx b (g.conn a c) d (.inr (.inl (g.geodesic hx a hw))),
    g.zeroC hx b c (g.conn a d) (.inr (.inr (g.geodesic hx a hz)))]
  simp

lemma diffHZero (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) (e : Y x = 0) :
    D S X (H S ν Y Z) x = H S ν (connection S T X Y) Z x := by
  have a := g.zeroC hx hX hY hZ (.inr (.inl e))
  unfold C at a
  have b : H S ν Y (connection S T X Z) x = 0 := by simp [H,D,e]
  rw [b,sub_zero] at a
  exact sub_eq_zero.mp a

lemma diffC (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) (hW : TangentField S T W)
    (ez : connection S T Y Z x = 0) (ew : connection S T Y W x = 0) :
    D S X (C S T ν Y Z W) x =
      D S X (D S Y (H S ν Z W)) x -
      H S ν (connection S T X (connection S T Y Z)) W x -
      H S ν (connection S T X (connection S T Y W)) Z x := by
  unfold C
  rw [g.subD hx hX ((g.smoothD hY (g.smoothH hZ hW)).subS (g.smoothH (g.conn hY hZ) hW))
    (g.smoothH hZ (g.conn hY hW)),
    g.subD hx hX (g.smoothD hY (g.smoothH hZ hW)) (g.smoothH (g.conn hY hZ) hW),
    g.diffHZero hx hX (g.conn hY hZ) hW ez,
    g.extD hx hX (g.smoothH hZ (g.conn hY hW)) (b := H S ν (connection S T Y W) Z)
      (fun _ hy => g.symH hy hZ (g.conn hY hW)),
    g.diffHZero hx hX (g.conn hY hW) hZ ew]

lemma commuteC (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) (hW : TangentField S T W)
    (xy : connection S T X Y x = 0) (yx : connection S T Y X x = 0)
    (xz : connection S T X Z x = 0) (xw : connection S T X W x = 0)
    (yz : connection S T Y Z x = 0) (yw : connection S T Y W x = 0) :
    -D S X (C S T ν Y Z W) x - -D S Y (C S T ν X Z W) x =
      H S ν (curvature S T X Y Z) W x + H S ν (curvature S T X Y W) Z x := by
  have eb : bracket S X Y x = 0 := by rw [g.torsion hx hX hY,xy,yx,sub_zero]
  have ef := g.flat hx hX hY (g.smoothH hZ hW)
  have ez : D S (bracket S X Y) (H S ν Z W) x = 0 := by rw [D,eb,map_zero]
  rw [ez,sub_eq_zero] at ef
  have er (U : E n → E n) : curvature S T X Y U x =
      connection S T X (connection S T Y U) x - connection S T Y (connection S T X U) x := by
    unfold curvature
    have u : connection S T (bracket S X Y) U x = 0 := by
      unfold connection
      rw [eb,map_zero,map_zero]
    rw [u,sub_zero]
  rw [g.diffC hx hX hY hZ hW yz yw,g.diffC hx hY hX hZ hW xz xw,ef]
  simp only [H,D,er,map_sub,inner_sub_right]
  ring

lemma curvP (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) :
    curvature S T X Y Z x = curvature S T (fun y => project T y (X x))
      (fun y => project T y (Y x)) (fun y => project T y (Z x)) x := by
  rw [g.gauss hx hX hY hZ,g.gauss hx (g.parallel _) (g.parallel _) (g.parallel _)]
  simp only [H,D,fixP (hX.2 x hx),fixP (hY.2 x hx),fixP (hZ.2 x hx)]

omit g in
lemma curvMem (S : Set (E n)) (T : E n → Submodule ℝ (E n)) (X Y Z : E n → E n) (x : E n) :
    curvature S T X Y Z x ∈ T x :=
  (T x).sub_mem ((T x).sub_mem (memP _ _ _) (memP _ _ _)) (memP _ _ _)

lemma commute (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) (hW : TangentField S T W) :
    let h := secondForm S T ν
    let dd := covariant S T (covariant S T h)
    dd x ![X x,Y x,Z x,W x] - dd x ![Y x,X x,Z x,W x] =
      -h x ![curvature S T X Y Z x,W x] - h x ![Z x,curvature S T X Y W x] := by
  dsimp only
  have a := hX.2 x hx
  have b := hY.2 x hx
  have c := hZ.2 x hx
  have d := hW.2 x hx
  have p := g.parallel (X x)
  have q := g.parallel (Y x)
  rw [g.dd hx a b c d,g.dd hx b a c d,
    g.commuteC hx p q (g.parallel _) (g.parallel _) (g.geodesic hx p b)
      (g.geodesic hx q a) (g.geodesic hx p c) (g.geodesic hx p d)
      (g.geodesic hx q c) (g.geodesic hx q d),
    g.form hx (curvMem _ _ _ _ _ _) d,g.form hx c (curvMem _ _ _ _ _ _),
    g.symN hx (curvMem _ _ _ _ _ _) c,g.curvP hx hX hY hZ,g.curvP hx hX hY hW]
  simp only [H,D,fixP c,fixP d,neg_neg,sub_neg_eq_add]

omit g in
lemma shapeD (hx : x ∈ S) (hX : TangentField S T X) :
    shape S T ν x (X x) = -D S X ν x := by
  unfold shape
  rw [fixP (hX.2 x hx)]
  rfl

lemma gaussForm (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (hZ : TangentField S T Z) :
    curvature S T X Y Z x =
    secondForm S T ν x ![Y x,Z x] • shape S T ν x (X x) -
    secondForm S T ν x ![X x,Z x] • shape S T ν x (Y x) +
    ⟪Y x,Z x⟫_ℝ • X x - ⟪X x,Z x⟫_ℝ • Y x := by
  rw [g.gauss hx hX hY hZ,g.form hx (hY.2 x hx) (hZ.2 x hx),
    g.form hx (hX.2 x hx) (hZ.2 x hx),shapeD (ν := ν) hx hX,shapeD (ν := ν) hx hY,
    real_inner_comm (Y x) (Z x),real_inner_comm (X x) (Z x),neg_smul_neg,neg_smul_neg]
  rfl

lemma formShape (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y) :
    secondForm S T ν x ![X x,Y x] = ⟪shape S T ν x (X x),Y x⟫_ℝ := by
  rw [g.form hx (hX.2 x hx) (hY.2 x hx),shapeD hx hX,inner_neg_left,real_inner_comm]
  rfl

lemma principal (hx : x ∈ S) (hX : TangentField S T X) (hY : TangentField S T Y)
    (a b : ℝ) (ex : ‖X x‖ = 1) (ey : ‖Y x‖ = 1) (eo : ⟪X x,Y x⟫_ℝ = 0)
    (ax : shape S T ν x (X x) = a • X x) (ay : shape S T ν x (Y x) = b • Y x) :
    curvature S T X Y X x = -(1+a*b) • Y x ∧
    curvature S T X Y Y x = (1+a*b) • X x := by
  have oe : ⟪Y x,X x⟫_ℝ = 0 := by rw [real_inner_comm,eo]
  rw [g.gaussForm hx hX hY hX,g.gaussForm hx hX hY hY,
    g.formShape hx hY hX,g.formShape hx hX hX,g.formShape hx hY hY,g.formShape hx hX hY,
    ax,ay]
  simp [real_inner_smul_left,ex,ey,eo,oe]
  constructor <;> module

end Geo

lemma linkGeo {m : ℕ} {S : Set (E (m+1))} {T : E (m+1) → Submodule ℝ (E (m+1))}
    {ν : E (m+1) → E (m+1)} (h : IsLink S T) (k : LinkNormal S T ν) : Geo S T ν := by
  obtain ⟨hm,hs,he⟩ := h
  refine ⟨?_,by omega,fun y hy => ?_,k.1,k.2⟩
  · rw [show m+1-2 = m-1 by omega]
    exact he
  · simpa [Metric.mem_sphere] using hs hy

theorem sphericalGaussCodazzi : SphericalIdentities := by
  intro m S T ν h k x hx X Y Z W hX hY hZ hW
  have g := linkGeo h k
  refine ⟨?_,g.formShape hx hX hY,?_,?_,g.gaussForm hx hX hY hZ,
    g.principal hx hX hY,g.commute hx hX hY hZ hW⟩
  · rw [g.splitD hx hX hY,g.form hx (hX.2 x hx) (hY.2 x hx),real_inner_comm (X x) (Y x)]
    unfold Geo.H D
    simp only [neg_smul]
    abel
  · rw [g.form hx (hX.2 x hx) (hY.2 x hx),g.form hx (hY.2 x hx) (hX.2 x hx),
      g.symN hx (hX.2 x hx) (hY.2 x hx)]
  · rw [g.cov hx hX hY hZ,g.cov hx hY hX hZ,g.cod hx hX hY hZ]

end A056.SmoothLink
