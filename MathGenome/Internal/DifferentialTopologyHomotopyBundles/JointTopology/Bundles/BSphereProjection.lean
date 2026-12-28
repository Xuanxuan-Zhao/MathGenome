import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSphereProjection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CupCap

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open CategoryTheory P202Specs.AlexanderWhitney
open Top03Specs.LocalSingular (postcompose vertex simplexArrow precompose)
open P202Specs.SingularChains (Simplex)
open scoped TensorProduct Simplicial
namespace JointTopology.SphereProjection
open SphereGysinSpec SphereLiftSpec BOrientationSpec BundleOrientationSpec ThomSpec LocalSystems CupCapSpec
universe u v w
variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {L : System.{u,v} R X} {d k n : ℕ}

abbrev scalar (b : Cc (constLine R X) d) (f : ⦋d⦌ ⟶ ⦋n⦌) (s : Simplex (TopCat.of X) n) : R :=
  readFace (L := constLine R X) b f s

/-- Left scalar cup product with an explicit output degree for reindexing. -/
def act (L : System.{u,v} R X) (h : d+k=n) (b : Cc (constLine R X) d)
    (x : Cc L k) : Cc L n := fun s =>
  scalar (R := R) b (intervalInclusion 0 d n (by omega)) s •
    readFace (L := L) x (intervalInclusion d k n h.le) s

lemma face (b : Cc (constLine R X) d) (x : Cc L k) (g : ⦋d+k⦌ ⟶ ⦋n⦌)
    (s : Simplex (TopCat.of X) n) :
    readFace (L := L) (act L rfl b x) g s =
      scalar (R := R) b (intervalInclusion 0 d (d+k) (by omega) ≫ g) s •
      readFace (L := L) x (intervalInclusion d k (d+k) le_rfl ≫ g) s := by
  unfold scalar
  rw [← CupCap.read_comp, ← CupCap.read_comp]
  unfold readFace act
  rw [map_smul]
  rfl

lemma deriv (b : Cc (constLine R X) d) (x : Cc L k)
    (hb : coboundary (X := TopCat.of X) (constLine R X) d b = 0) :
    coboundary (X := TopCat.of X) L (d+k) (act L rfl b x) =
      (-1 : ℤ)^d • act L (by omega) b (coboundary (X := TopCat.of X) L k x) := by
  funext s
  rw [CupCap.d_read]
  simp only [face]
  rw [CupCap.aw_sum d k (fun f g => scalar (R := R) b f s • readFace (L := L) x g s)]
  let f := intervalInclusion 0 (d+1) (d+k+1) (by omega)
  let g := intervalInclusion (d+1) k (d+k+1) (by omega)
  have hz : scalar (R := R) (coboundary (X := TopCat.of X) (constLine R X) d b) f s • readFace (L := L) x g s = 0 := by
    rw [hb]
    change (0:R) • _ = _
    rw [zero_smul]
  unfold scalar at hz
  rw [CupCap.read_d] at hz
  simp only [Finset.sum_smul, smul_assoc] at hz
  rw [hz, zero_add]
  simp only [act, scalar, CupCap.read_d, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : Fiber L s => (-1 : ℤ)^d • z) (smul_comm _ _ _)

lemma closed (x : Z L k) : coboundary (X := TopCat.of X) L k x.val.val = 0 :=
  congrArg Subtype.val (LinearMap.mem_ker.mp x.property)

def cycle (L : System.{u,v} R X) (x : Cc L k) (hx : coboundary (X := TopCat.of X) L k x = 0) : Z L k :=
  ⟨⟨x, fun _ hs => (hs (Top03Specs.LocalSingular.initial _)).elim⟩,
    LinearMap.mem_ker.mpr (Subtype.ext hx)⟩

lemma act_zero (b : Cc (constLine R X) d) (h : d+k=n) :
    act L h b 0 = 0 := by
  funext s
  simp [act, readFace]

lemma act_closed (b : Cc (constLine R X) d) (x : Cc L k)
    (hb : coboundary (X := TopCat.of X) (constLine R X) d b = 0) (hx : coboundary (X := TopCat.of X) L k x = 0) :
    coboundary (X := TopCat.of X) L (d+k) (act L rfl b x) = 0 := by
  rw [deriv b x hb, hx, act_zero, smul_zero]

variable {Y : Type w} [TopologicalSpace Y]
lemma pull_closed (f : TopCat.of Y ⟶ TopCat.of X) (x : Z L k) :
    coboundary (pullback f L) k (restrictAlong f (A := L) x.val.val) = 0 := by
  have e := (((Compare.maps (K := L) f k).2 (𝟙 (pullback f L))).1).2 x.val.val
  rw [closed x, map_zero] at e
  exact e

variable (V : VBundle ℝ X) (g : V.Metric) (O : Orientation V) (M : System.{u,v} R X)
abbrev diskProj := (diskIn V g).map ≫ projection V
abbrev resD (k : ℕ) := pull (incl V g) (K := D V g M) (𝟙 _) k

/-- Correct a closed lift of a cohomologous representative by an extended coboundary. -/
lemma diskLift (x y : Z (S V g M) k) (he : cl x = cl y)
    (z : Cc (D V g M) k) (hz : resD V g M k z = y.val.val)
    (hc : coboundary (X := (diskPair V g).space) (D V g M) k z = 0) :
    ∃ t : Cc (D V g M) k, resD V g M k t = x.val.val ∧ coboundary (X := (diskPair V g).space) (D V g M) k t = 0 := by
  have hm := (Submodule.Quotient.eq _).mp he
  change (x-y).val ∈ boundaries R (EulerSpec.base (Space V g)) (S V g M) k at hm
  cases k with
  | zero =>
    have eq : x.val.val - y.val.val = 0 := congrArg Subtype.val (show (x-y).val = 0 from hm)
    exact ⟨z, hz.trans (sub_eq_zero.mp eq).symm, hc⟩
  | succ n =>
    obtain ⟨a,ha⟩ := hm
    have hd : coboundary (X := TopCat.of (Space V g)) (S V g M) n a.val = x.val.val - y.val.val := congrArg Subtype.val ha
    obtain ⟨u,hu,_⟩ := LocalHomology.extendZero _
      (P202.RelativeSingularChains.simplex_injective (diskPair V g) n)
      (fun s => Fiber (X := (diskPair V g).space) (D V g M) s) a.val
    have hr : resD V g M n u = a.val := funext hu
    have hcomm : coboundary (X := TopCat.of (Space V g)) (S V g M) n (resD V g M n u) =
        resD V g M (n+1) (coboundary (X := (diskPair V g).space) (D V g M) n u) :=
      (((Compare.maps (K := D V g M) (incl V g) n).2 (𝟙 _)).1).2 u
    refine ⟨coboundary (X := (diskPair V g).space) (D V g M) n u + z, ?_, ?_⟩
    · rw [map_add, ← hcomm, hr, hd, hz, sub_add_cancel]
    · rw [map_add, hc, add_zero]
      exact (Compare.absolute (X := (diskPair V g).space) (D V g M) n).1.2.2.2 u

section Products
universe t
variable {K : System.{u,t} R X} {q r : ℕ}
def prodC (L : System.{u,v} R X) (K : System.{u,t} R X) (a : Cc L q) (b : Cc K r) :
    Cc (tensor (X := TopCat.of X) L K) (q+r) := fun s =>
  readFace (L := L) a (intervalInclusion 0 q _ (by omega)) s ⊗ₜ[R]
    readFace (L := K) b (intervalInclusion q r _ le_rfl) s

lemma zero_prod (b : Cc K r) : prodC L K (q := q) 0 b = 0 := by
  funext s
  simp [prodC, readFace]

lemma prod_face (a : Cc L q) (b : Cc K r) (g : ⦋q+r⦌ ⟶ ⦋n⦌) (s : Simplex (TopCat.of X) n) :
    readFace (L := tensor (X := TopCat.of X) L K) (prodC L K a b) g s =
      readFace (L := L) a (intervalInclusion 0 q (q+r) (by omega) ≫ g) s ⊗ₜ[R]
      readFace (L := K) b (intervalInclusion q r (q+r) le_rfl ≫ g) s := by
  rw [← CupCap.read_comp, ← CupCap.read_comp]
  rfl

lemma assoc (b : Cc (constLine R X) d) (x : Cc L q) (a : Cc K r) :
    act (tensor (X := TopCat.of X) L K) (Nat.add_assoc d q r).symm b (prodC L K x a) =
      prodC L K (act L rfl b x) a := by
  funext s
  have h (i k : ℕ) (h : i+k ≤ d+q+r) (j l : ℕ) (h2 : j+l ≤ k) :
      intervalInclusion j l k h2 ≫ intervalInclusion i k (d+q+r) h =
      intervalInclusion (i+j) l (d+q+r) (by omega) := by
    ext m
    simp [intervalInclusion, Nat.add_assoc]
  change scalar (R := R) b _ s • readFace (L := tensor (X := TopCat.of X) L K)
    (prodC L K x a) _ s = readFace (L := L) (act L rfl b x) _ s ⊗ₜ[R] _
  rw [prod_face, face]
  simp only [h, Nat.zero_add, Nat.add_zero]
  rfl

variable {N : System.{u,t} R X}
lemma act_map (c : ∀ x : FundamentalGroupoid X, L.obj x ≃ₗ[R] N.obj x)
    (hc : ∀ {x y} (p : x ⟶ y) z, N.map p (c x z) = c y (L.map p z))
    (b : Cc (constLine R X) d) (x : Cc L k) (h : d+k=n) :
    act N h b (fun s => c ⟨vertex s 0⟩ (x s)) =
      fun s => c ⟨vertex s 0⟩ (act L h b x s) := by
  funext s
  let f := intervalInclusion d k n h.le
  unfold act readFace
  rw [map_smul]
  congr 1
  apply (along N f s).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (hc (simplexArrow f.op s) _).symm
  change _ = c _ (along L f s ((along L f s).symm _))
  rw [LinearEquiv.apply_symm_apply]

end Products

/-- Combine the Leibniz sign with the sign in the connecting formula. -/
lemma shift {m q : ℕ} (b : Cc (constLine R X) d) (x : Cc L (k+1))
    (a : Cc L n) (h : n=k+1) (i : d+n=m)
    (he : cast (congrArg (Cc L) h.symm) x = (-1 : ℤ)^q • a) :
    cast (congrArg (Cc L) (show d+k+1=m by omega))
      ((-1 : ℤ)^d • act L (by omega) b x) =
    (-1 : ℤ)^(d+q) • act L i b a := by
  subst n
  have hx : x = (-1 : ℤ)^q • a := he
  have j : m=d+k+1 := by omega
  subst m
  rw [hx, pow_add, mul_smul]
  change (-1 : ℤ)^d • act L _ b ((-1 : ℤ)^q • a) = _
  congr 1
  funext s
  simp only [act, readFace, Pi.smul_apply, map_zsmul]
  exact smul_comm _ _ _

abbrev onD {K : System.{u,v} R X} (a : Cc K k) :
    Cc (D V g K) k := fun s => a (postcompose (diskProj V g) s)

abbrev thomD (a : Cochain (twist V R O.system) V.rank) :
    Cc (D V g (line V O R)) V.rank :=
  fun s => a (postcompose (diskIn V g).map s)

abbrev rhs (c : contraction V O M) {q : ℕ} (x : Cc (T V O M) q)
    (a : Cochain (twist V R O.system) V.rank) : Cc (D V g M) (q+V.rank) :=
  fun s => c (V.proj (vertex (postcompose (diskIn V g).map s) 0))
    (ThomIsoSpec.right V O R (T V O M) q x a (postcompose (diskIn V g).map s))

/-- Parallelness moves the contraction through transport from the back face. -/
lemma commute (c : contraction V O M) (hc : Parallel V O M c)
    {q : ℕ} (b : Cc (constLine R X) d) (x : Cc (T V O M) q)
    (a : Cochain (twist V R O.system) V.rank) :
    act (D V g M) (Nat.add_assoc d q V.rank).symm (onD V g (K := constLine R X) b)
      (rhs V g O M c x a) =
    rhs V g O M c (act (T V O M) rfl b x) a := by
  let L := D V g (T V O M)
  let K := D V g (line V O R)
  let U := tensor (X := (diskPair V g).space) L K
  let e : ∀ p : FundamentalGroupoid (diskPair V g).space, U.obj p ≃ₗ[R] (D V g M).obj p :=
    fun p => c (diskProj V g p.as)
  have he : ∀ {p t} (f : p ⟶ t) z, (D V g M).map f (e p z) = e t (U.map f z) :=
    fun f z => hc ((FundamentalGroupoid.map (projection V).hom).map ((FundamentalGroupoid.map (diskIn V g).map.hom).map f)) z
  let u := onD V g (K := constLine R X) b
  let v := onD V g (K := T V O M) x
  let w := thomD V g O a
  refine (act_map (L := U) (N := D V g M) e he u (prodC L K v w)
    (Nat.add_assoc d q V.rank).symm).trans ?_
  rw [assoc]
  rfl

lemma rhs_zero (c : contraction V O M) (q : ℕ)
    (a : Cochain (twist V R O.system) V.rank) :
    rhs V g O M c (q := q) 0 a = 0 := by
  funext s
  let L := D V g (T V O M)
  let K := D V g (line V O R)
  let p := diskProj V g (vertex s 0)
  change c p (prodC L K (q := q) 0 (thomD V g O a) s) = 0
  rw [zero_prod]
  exact map_zero (c p)

lemma restrict_act (b : Cc (constLine R X) d) (z : Cc (D V g M) k) (x : Cc (S V g M) k)
    (hz : ∀ s, z (postcompose (incl V g) s) = x s) :
    ∀ s, act (D V g M) rfl (onD V g (K := constLine R X) b) z (postcompose (incl V g) s) =
      act (S V g M) rfl (restrictAlong (piS V g) (A := constLine R X) b) x s := by
  have h : resD V g M k z = x := funext hz
  subst x
  intro s
  rfl

theorem projection_conditional : SphereProjectionSpec.projectionType.{u,v,w} := by
  intro X _ R _ V g O M A data graph d k b x
  obtain ⟨_,ex,ind,c,e,a,t,hc,hp,_,he,ha,ht,_⟩ := data
  have G := graph c e a t hc hp he ha ht
  let B := restrictAlong (piS V g) (A := constLine R X) b.val.val
  let U := onD V g (K := constLine R X) b.val.val
  have hU : coboundary (X := (diskPair V g).space) (constLine R (diskPair V g).space) d U = 0 :=
    pull_closed (diskProj V g) b
  let z := cycle (S V g M) (act (S V g M) rfl B x.val.val)
    (act_closed B x.val.val (pull_closed (piS V g) b) (closed x))
  refine ⟨z,rfl,?_,?_⟩
  · intro q h y hy
    obtain ⟨l,hl,hd⟩ := (G k q h x y).mp hy
    let w := cycle (T V O M) (act (T V O M) rfl b.val.val y.val.val)
      (act_closed b.val.val y.val.val (closed b) (closed y))
    refine ⟨w,rfl,(G _ _ _ z w).mpr ⟨act (D V g M) rfl U l,
      restrict_act V g M b.val.val l x.val.val hl, ?_⟩⟩
    erw [deriv U l hU]
    exact (shift (L := D V g M) (q := q) U _ (rhs V g O M c y.val.val t.val.val) h
      (Nat.add_assoc d q V.rank).symm hd).trans
      (congrArg (fun v => (-1 : ℤ)^(d+q) • v) (commute V g O M c hp b.val.val y.val.val t.val.val))
  · intro hk m h
    obtain ⟨y,hy⟩ := ex.2.2.1 k hk (cl x)
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      obtain ⟨w,hw,hw'⟩ := ind k y
      obtain ⟨l,hl,hd⟩ := diskLift V g M x w (hy.symm.trans hw')
        (onD V g (K := M) y.val.val) hw.symm (pull_closed (diskProj V g) y)
      apply (G _ _ h z 0).mpr
      refine ⟨act (D V g M) rfl U l, restrict_act V g M b.val.val l x.val.val (congrFun hl), ?_⟩
      erw [act_closed U l hU hd]
      change cast _ (0 : Cc (D V g M) (d+k+1)) =
        (-1 : ℤ)^m • rhs V g O M c (q := m) 0 t.val.val
      rw [rhs_zero, smul_zero]
      exact (show ∀ i j (p : i = j), cast (congrArg (Cc (D V g M)) p)
        (0 : Cc (D V g M) i) = 0 from fun i j p => by subst j; rfl) _ _ h.symm

end JointTopology.SphereProjection

universe v8_closure_d01005f5b476332e_u0 v8_closure_d01005f5b476332e_u1 v8_closure_d01005f5b476332e_u2
theorem _root_.«JointTopology».«SphereProjection».«projection» : _root_.«JointTopology».«SphereProjectionSpec».«projectionType».{v8_closure_d01005f5b476332e_u0, v8_closure_d01005f5b476332e_u1, v8_closure_d01005f5b476332e_u2} :=
  @_root_.«JointTopology».«SphereProjection».«projection_conditional».{v8_closure_d01005f5b476332e_u0, v8_closure_d01005f5b476332e_u1, v8_closure_d01005f5b476332e_u2}
