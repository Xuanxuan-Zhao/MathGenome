import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEMFinite
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_12
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u v
namespace JointTopology.Homotopy.HMinimalStage
open P202.Cellular HTrunc.Spec HPi.Spec PL PL.Integration HUniversalPrimitive.Spec
open HUniversalPrimitive HReplacements.Spec HHirschDisk HHirschLayer Twist
open HFreeAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open private nullZero from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTrunc

lemma gradedMap {U : ℕ → Type v} [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    {A : CDGA.{u}} (f : Lambda U →ₐ[ℚ] A)
    (hf : ∀ i x, f (generator U i x) ∈ A.grade i) :
    ∀ i a, a ∈ lambdaGrade U i → f a ∈ A.grade i := by
  intro i a ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem a ha =>
    change Monomial U i a at ha
    induction ha with
    | unit => rw [map_one]; exact SetLike.one_mem_graded _
    | cons i x _ ih => rw [map_mul]; exact SetLike.mul_mem_graded (hf i x) ih

theorem start : Spec.start.{u} := by
  intro S P X _ _ x hx T
  have tr : Truncated (T.i x) 0 := by
    intro r _
    cases r with
    | zero => exact (T.low 0 le_rfl).surjective.subsingleton
    | succ r => exact T.high _ (by omega)
  obtain ⟨H⟩ := nullZero _ T.vertex _ tr (ContinuousMap.id _) rfl
  let U := fun _ : ℕ => PEmpty.{u+1} →₀ ℚ
  have sub (i) (x : U i) : x = 0 := Subsingleton.elim _ _
  let A := plain U
  let B := Alg P T.space
  obtain ⟨f,hf,_⟩ := universal U B (fun _ => 0) (by simp)
  obtain ⟨ε,ed,_⟩ := HEMInduct.aug P C5_12.contraction (T.i x)
  let s := ε.comp f
  have hs : (Algebra.ofId ℚ (Lambda U)).comp s = AlgHom.id ℚ _ := by
    apply gen_ext
    intro i a
    simp [sub i a]
  have sc (a : A) : algebraMap ℚ A (s a) = a := DFunLike.congr_fun hs a
  have bij : Function.Bijective (algebraMap ℚ A) :=
    ⟨Function.LeftInverse.injective (g := s) (fun q => s.commutes q), fun a => ⟨_,sc a⟩⟩
  let F : CDGA.Hom A B := {
    toAlgHom := f
    graded := gradedMap (A := B) f (by intros; rw [hf]; exact zero_mem _) _ _
    chain := by
      intro a
      obtain ⟨q,rfl⟩ := bij.surjective a
      change f 0 = B.d (f (algebraMap ℚ A q))
      rw [map_zero,Algebra.algebraMap_eq_smul_one,map_smul,map_one,map_smul,B.d_one,smul_zero] }
  let N : Minimal A := ⟨U,fun _ _ => inferInstance,AlgEquiv.refl,fun _ _ => Iff.rfl,
    fun _ _ => zero_mem _⟩
  refine ⟨⟨A,N,F,?_⟩,fun _ => (inferInstance : Subsingleton (PEmpty.{u+1} →₀ ℚ)),bij⟩
  rw [quasi_iff]
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply]
  constructor
  · intro a _ y hy
    refine ⟨0,?_⟩
    change f a = _ at hy
    rw [map_zero,← sc a,show s a = 0 from (congrArg ε hy).trans (ed y),map_zero]
  · intro a ha
    obtain ⟨q,z,hz⟩ := HEMInduct.contract_simple P (T.i x) ⟨H.toHomotopy⟩ a ha
    exact ⟨q • (1 : A),rfl,z,by rw [map_smul,map_one,hz,add_sub_cancel_left]⟩

/-- Reindex a labelled space to account for choices of Hurewicz normalization. -/
lemma changeHure {S : SimplexSystem} {P : PolynomialForms.{u} S} {J : Integral S}
    {h k : HUniversal.Spec.Hure.{u}} (hh : HUniversal.Spec.normalized h)
    (hk : HUniversal.Spec.normalized k)
    {W : Type u} [AddCommGroup W] [Module ℚ W] {ι : Type} [Fintype ι]
    {b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)} {r : ℕ}
    (free : C5_14.Spec.FreeEM P J h b r) : C5_14.Spec.FreeEM P J k b r := by
  intro Z _ _ _ N a ha j hj
  obtain ⟨_,bh,mh⟩ := HEMFinite.firstGroup hh N
  obtain ⟨_,bk,mk⟩ := HEMFinite.firstGroup hk N
  let e := (Equiv.ofBijective _ bh).trans (Equiv.ofBijective _ bk).symm
  have he (x) : k r Z N.point (e x) = h r Z N.point x :=
    (Equiv.ofBijective _ bk).apply_symm_apply _
  let t : positivePi r Z N.point ≃* positivePi r Z N.point :=
    { toEquiv := e
      map_mul' := by
        intro x y
        change e (x*y) = e x * e y
        apply bk.injective
        rw [he,mk,he,he,mh] }
  let M : HUniversal.Spec.Model W r Z := { N with label := t.trans N.label }
  apply free Z M a _ j hj
  intro i
  refine ⟨(ha i).1,?_⟩
  intro x c hc
  exact (ha i).2 (e x) c (by rw [he]; exact hc)

/-- Project a total cohomology lift and its correction to the required degrees. -/
lemma liftCycle {A B : CDGA.{u}} (f : CDGA.Hom A B) (hf : f.IsQuasiIso)
    {n : ℕ} (a : ↥(B.grade (n+1))) (ha : B.d a.val = 0) :
    ∃ x : ↥(A.grade (n+1)), A.d x.val = 0 ∧
      ∃ y : ↥(B.grade n), f.toAlgHom x.val = a.val + B.d y.val := by
  have sur := ((quasi_iff f).mp hf).2
  simp only [Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply] at sur
  obtain ⟨x,hx,y,hy⟩ := sur a.val ha
  refine ⟨⟨pr A (n+1) x,(DirectSum.decompose A.grade x _).property⟩,?_,
    ⟨pr B n (-y),(DirectSum.decompose B.grade (-y) _).property⟩,?_⟩
  · exact (graded_d A _ _).trans (by rw [hx,map_zero])
  · change f.toAlgHom (pr A _ x) = a.val + B.d (pr B n (-y))
    rw [← pr_map,graded_d,map_neg,map_neg,← hy,map_sub,
      show pr B (n+1) a.val = a.val by
        simp [pr,GradedAlgebra.proj_apply]]
    abel


section
variable {A : CDGA.{u}} {ι : Type} {m : ℕ} {ω : ι → ↥(A.grade (m+1))}
    (M : Minimal A) (D : HUniversalPrimitive.Spec.Extension A m ω)

abbrev both (i : ℕ) := M.V i × V ι m i

def forgetD (B : CDGA.{u}) : CDGA.{u} :=
  { B with d := 0, degree := by intros; exact zero_mem _, square := by simp, leibniz := by simp }

/-- Use the universal property on the underlying graded algebras. -/
lemma eliminate {R : CDGA.{u}} (f : A →ₐ[ℚ] R) (g : Lambda (V ι m) →ₐ[ℚ] R)
    (hf : ∀ i a, a ∈ A.grade i → f a ∈ R.grade i)
    (hg : ∀ i v, v ∈ lambdaGrade (V ι m) i → g v ∈ R.grade i) :
    ∃ t : D.T →ₐ[ℚ] R, (∀ a, t (D.l.toAlgHom a) = f a) ∧
      (∀ v, t (D.j v) = g v) ∧ ∀ i a, a ∈ D.T.grade i → t a ∈ R.grade i := by
  let l : CDGA.Hom (forgetD A) (forgetD D.T) :=
    { toAlgHom := D.l.toAlgHom, graded := fun h => D.l.graded h, chain := fun _ => map_zero _ }
  let E : HUniversalPrimitive.Spec.Extension (forgetD A) m (fun _ : ι => 0) :=
    ⟨forgetD D.T,l,D.j,D.graded,D.e,D.pure,fun _ => (map_zero D.l.toAlgHom).symm⟩
  let F : CDGA.Hom (forgetD A) (forgetD R) :=
    { toAlgHom := f, graded := hf _ _, chain := fun _ => map_zero _ }
  obtain ⟨t,ht,gr⟩ := eval_algebra E F g hg
  refine ⟨t,?_,?_,gr⟩
  · intro a
    have h := ht a 1; rw [map_one,mul_one,map_one,mul_one] at h; exact h
  · intro v
    have h := ht 1 v; rw [map_one,one_mul,map_one,one_mul] at h; exact h

/-- The two inclusions freely generate the extension on the direct sum. -/
lemma presentation :
    ∃ e : Lambda (both (ι := ι) (m := m) M) ≃ₐ[ℚ] D.T,
      (∀ i a, e a ∈ D.T.grade i ↔ a ∈ lambdaGrade (both (ι := ι) (m := m) M) i) ∧
      ∀ i x y, e (generator _ i (x,y)) =
        D.l.toAlgHom (M.e (generator M.V i x)) + D.j (generator (V ι m) i y) := by
  let U := both (ι := ι) (m := m) M
  let R := plain U
  let p (i) : U i →ₗ[ℚ] D.T :=
    (D.l.toAlgHom.toLinearMap.comp (M.e.toLinearMap.comp (generator M.V i))).coprod
      (D.j.toLinearMap.comp (generator (V ι m) i))
  have pg (i x) : p i x ∈ D.T.grade i :=
    add_mem (D.l.graded ((M.graded _ _).mpr (gen_mem M.V i x.1)))
      (D.graded _ _ (gen_mem _ i x.2))
  obtain ⟨F,hF,_⟩ := universal U D.T p (fun i j x y => D.T.comm (pg i x) (pg j y))
  have fg := gradedMap (A := D.T) F (fun i x => hF i x ▸ pg i x)
  let a (i) := (generator U i).comp (LinearMap.inl ℚ (M.V i) (V ι m i))
  let b (i) := (generator U i).comp (LinearMap.inr ℚ (M.V i) (V ι m i))
  have ag (i x) : a i x ∈ R.grade i := gen_mem U i (x,0)
  have bg (i y) : b i y ∈ R.grade i := gen_mem U i (0,y)
  obtain ⟨l,hl,_⟩ := universal M.V R a (fun i j x y => R.comm (ag i x) (ag j y))
  obtain ⟨r,hr,_⟩ := universal (V ι m) R b (fun i j x y => R.comm (bg i x) (bg j y))
  obtain ⟨G,gl,gr,gg⟩ := eliminate D (R := R) (l.comp M.e.symm.toAlgHom) r
    (fun i z hz => gradedMap (A := R) l (by intros; rw [hl]; apply ag) i _
      ((M.graded _ _).mp (by simpa using hz)))
    (gradedMap (A := R) r (by intros; rw [hr]; apply bg))
  have fp (i x y) : F (generator U i (x,y)) =
      D.l.toAlgHom (M.e (generator M.V i x)) + D.j (generator (V ι m) i y) := hF _ _
  have gf : G.comp F = AlgHom.id ℚ (Lambda U) := by
    apply gen_ext
    rintro i ⟨x,y⟩
    simp only [AlgHom.comp_apply,fp,map_add,gl,gr,AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply,hl,hr]
    change generator U i (x,0) + generator U i (0,y) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]; rfl
  have fl : F.comp l = D.l.toAlgHom.comp M.e.toAlgHom := by
    apply gen_ext
    intro i x
    rw [AlgHom.comp_apply,hl]
    change F (generator U i (x,0)) = D.l.toAlgHom (M.e _)
    rw [fp,map_zero,map_zero,add_zero]
  have fr : F.comp r = D.j := by
    apply gen_ext
    intro i y
    rw [AlgHom.comp_apply,hr]
    change F (generator U i (0,y)) = _
    rw [fp,map_zero,map_zero,map_zero,zero_add]
  have fG : F.comp G = AlgHom.id ℚ D.T := by
    apply ext_alg D (B := D.T)
    · intro z
      change F (G (D.l.toAlgHom z)) = D.l.toAlgHom z
      rw [gl,AlgHom.comp_apply]
      rw [← AlgHom.comp_apply,fl]
      simp
    · intro i
      rw [AlgHom.comp_apply,gr,← AlgHom.comp_apply,fr]; rfl
  let e := AlgEquiv.ofAlgHom F G fG gf
  refine ⟨e,fun i z => ⟨fun hz => ?_,fg i z⟩,fp⟩
  have h := gg i _ hz
  change G (F z) ∈ lambdaGrade U i at h
  rwa [← AlgHom.comp_apply,gf,AlgHom.id_apply] at h

def products (B : CDGA.{u}) (n : ℕ) := Submodule.span ℚ
    {z | ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ i+j = n ∧
      ∃ a ∈ B.grade i, ∃ b ∈ B.grade j, z = a*b}

lemma oldProducts {n : ℕ} {z : A} (hz : z ∈ products A n) :
    D.l.toAlgHom z ∈ products D.T n := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem z h =>
    obtain ⟨i,j,hi,hj,e,a,ha,b,hb,rfl⟩ := h
    rw [map_mul]
    exact Submodule.subset_span ⟨i,j,hi,hj,e,_,D.l.graded ha,_,D.l.graded hb,rfl⟩

/-- The first letter has degree strictly below m, leaving degree at least two. -/
lemma highProducts (bound : ∀ i, m ≤ i → Subsingleton (M.V i))
    (z : A) (hz : z ∈ A.grade (m+1)) : z ∈ products A (m+1) := by
  obtain ⟨a,rfl⟩ := M.e.surjective z
  replace hz := (M.graded _ _).mp hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem a ha =>
    suffices ∀ n w, Monomial M.V n w → n = m+1 → M.e w ∈ products A (m+1) from
      this _ _ ha rfl
    intro n w hw hn
    cases hw with
    | unit => omega
    | @cons j w i x hw =>
      by_cases hi : 2 ≤ i ∧ i < m
      · rw [map_mul]
        exact Submodule.subset_span ⟨i,j,hi.1,by omega,hn,_,
          (M.graded _ _).mpr (gen_mem _ _ _),_,(M.graded _ _).mpr (Submodule.subset_span hw),rfl⟩
      have : Subsingleton (M.V i) := if h : i < 2 then M.low i h else bound i (by omega)
      rw [Subsingleton.elim x 0,map_zero,zero_mul,map_zero]
      exact zero_mem _

lemma newProducts (bound : ∀ i, m ≤ i → Subsingleton (M.V i))
    (i : ℕ) (y : V ι m i) :
    D.T.d (D.j (generator (V ι m) i y)) ∈ products D.T (i+1) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add]; exact add_mem h k
  | single t q =>
    obtain ⟨t,rfl⟩ := t
    rw [show Finsupp.single (⟨t,rfl⟩ : {_i : ι // i = i}) q =
          q • Finsupp.single ⟨t,rfl⟩ (1 : ℚ) by simp,map_smul,map_smul,map_smul]
    apply Submodule.smul_mem
    change D.T.d (D.j (letterAt i t)) ∈ _
    rw [D.twist]
    exact oldProducts D (highProducts M bound _ (ω t).property)

lemma noLetters (ι : Type) {i m : ℕ} (h : i ≠ m) : Subsingleton (V ι m i) := by
  have : IsEmpty {_i : ι // i = m} := ⟨fun x => h x.property⟩
  unfold V
  infer_instance

lemma minimal (hm : 2 ≤ m) (bound : ∀ i, m ≤ i → Subsingleton (M.V i)) :
    ∃ N : Minimal D.T, (∃ e : ∀ i, (M.V i × V ι m i) ≃ₗ[ℚ] N.V i,
        ∀ i x y, N.e (generator N.V i (e i (x,y))) =
          D.l.toAlgHom (M.e (generator M.V i x)) + D.j (generator (V ι m) i y)) ∧
      ∀ i, m < i → Subsingleton (N.V i) := by
  obtain ⟨e,gr,he⟩ := presentation M D
  let U := both (ι := ι) (m := m) M
  have sub (i : ℕ) (h : i < 2 ∨ m < i) : Subsingleton (U i) := by
    have : Subsingleton (M.V i) := h.elim (M.low i) (fun l => bound i l.le)
    have := noLetters ι (i := i) (m := m) (by omega)
    exact inferInstanceAs (Subsingleton (M.V i × V ι m i))
  refine ⟨⟨U,fun i h => sub i (.inl h),e,gr,?_⟩,⟨fun _ => LinearEquiv.refl ℚ _,he⟩,
    fun i h => sub i (.inr h)⟩
  rintro i ⟨x,y⟩
  rw [he,map_add,← D.l.chain]
  exact add_mem (oldProducts D (M.decomposable i x)) (newProducts M D bound i y)
end

lemma quasiCompose {A B C : CDGA.{u}} {f : CDGA.Hom A B} {g : CDGA.Hom B C}
    (hg : g.IsQuasiIso) (hf : f.IsQuasiIso) : (compose g f).IsQuasiIso := by
  have eq : ⇑(compose g f).onCohomology = g.onCohomology ∘ f.onCohomology := by
    funext x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  unfold CDGA.Hom.IsQuasiIso
  rw [eq]
  exact Function.Bijective.comp hg hf

/-- Compare the two twists before pulling back from the path fiber to E. -/
theorem step : Spec.step.{u} := by
  intro S P J hJ
  obtain ⟨h,hh,hirsch⟩ := C5_14.principalStages P J hJ
  obtain ⟨t,ht,em⟩ := HEMFinite.finiteEM P J hJ
  refine ⟨h,hh,?_⟩
  intro W _ _ _ ι _ b r Y _ _ M B E _ _ _ _ _ q k j wj hOver L bound
  let := C1_6.cwGenerated B
  let := C1_6.cwGenerated E
  obtain ⟨pc,⟨α,hα⟩,comparison⟩ := hirsch W ι b (r+1) Y M
  have free := changeHure ht hh (em W ι b (r+1)).1
  have closed (i) : (Alg P B).d (res P k _ (α i)).val = 0 := by
    change (Alg P B).d ((pull P k).toAlgHom (α i).val) = 0
    rw [← (pull P k).chain,(hα i).1,map_zero]
  choose ω dω lift using fun i => liftCycle L.map L.quasi (res P k _ (α i)) (closed i)
  let τ := fun i => (⟨L.map.toAlgHom (ω i).val,L.map.graded (ω i).property⟩ : Form P B (r+3))
  obtain ⟨p,_,_,G,H,_,hp,_,_,qh,hl,_⟩ := comparison free B
    ⟨B,inferInstance,inferInstance,⟨ContinuousMap.HomotopyEquiv.refl B⟩⟩ k α hα τ lift
  obtain ⟨D⟩ := extension_exists ω dω
  obtain ⟨N,ne,nb⟩ := minimal L.minimal D (by omega) bound
  obtain ⟨R,rl,rj⟩ := extension_map D (compose G.l L.map)
    (fun i => ⟨_,letter_mem G i⟩) (fun i => G.twist i)
  have rj' : R.toAlgHom.comp D.j = G.j := letters_ext rj
  have hr := extensionOver D G L.map R rl (fun v => DFunLike.congr_fun rj' v)
  have dt (i) : (Alg P B).d (τ i).val = 0 := by
    change (Alg P B).d (L.map.toAlgHom (ω i).val) = 0
    rw [← L.map.chain,dω,map_zero]
  have qr : R.IsQuasiIso :=
    (Ext.quasi _ _ hr L.quasi (lowered D dω) (lowered G dt)).2
  refine ⟨pc,α,ω,D,N,compose (pull P j) (compose H R),hα,dω,lift,ne,nb,
    quasiCompose (C5_14.weakPL P j wj) (quasiCompose qh qr),?_⟩
  intro a
  change (pull P j).toAlgHom (H.toAlgHom (R.toAlgHom _)) = _
  rw [rl]
  change (pull P j).toAlgHom (H.toAlgHom (G.l.toAlgHom (L.map.toAlgHom a))) = _
  have eq : p.comp j = q := ContinuousMap.ext fun z => (hp (j z)).trans (hOver z)
  rw [hl,pull_comp,eq]

/-- Specialization to the simultaneous CW truncations. The rational module
structure and finiteness are needed only at the individual step. -/
theorem tower {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S)
    (laws : Laws S J) {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (x : X) (hx : x ∈ skeleton X 0) (hs : Subsingleton (positivePi 0 X x)) :
    ∃ (T : ∀ n, Stage x 0 n) (q : ∀ n, C((T (n+1)).space,(T n).space)),
    (∀ n, Cellular (q n) ∧ (q n).comp (T (n+1)).i = (T n).i) ∧
    (∃ L : PL.Model.{u,u} (Alg P (T 1).space), (∀ i, Subsingleton (L.minimal.V i)) ∧
      Function.Bijective (algebraMap ℚ L.source)) ∧
    ∀ (r : ℕ) [Module ℚ (additivePi (r+1) X x)] [FiniteDimensional ℚ (additivePi (r+1) X x)]
      (L : PL.Model.{u,u} (Alg P (T (r+1)).space)),
    (∀ i, r+2 ≤ i → Subsingleton (L.minimal.V i)) →
    ∃ (N : PL.Model.{u,u} (Alg P (T (r+2)).space)) (l : CDGA.Hom L.source N.source),
      (∀ i, r+2 < i → Subsingleton (N.minimal.V i)) ∧
      Nonempty (N.minimal.V (r+2) ≃ₗ[ℚ] (additivePi (r+1) X x →ₗ[ℚ] ℚ)) ∧
      (∀ i, i < r+2 → ∃ e : L.minimal.V i ≃ₗ[ℚ] N.minimal.V i,
        ∀ v, N.minimal.e (generator N.minimal.V i (e v)) =
          l.toAlgHom (L.minimal.e (generator L.minimal.V i v))) ∧
      ∀ z, N.map.toAlgHom (l.toAlgHom z) = (pull P (q (r+1))).toAlgHom (L.map.toAlgHom z) := by
  obtain ⟨T,q,hq,hk⟩ := C3_12.principalStages X x hx hs
  refine ⟨T,q,fun n => ⟨(hq n).1,(hq n).2.1⟩,start P X x hs (T 1),?_⟩
  intro r _ _ L low
  obtain ⟨label,_⟩ := (hq (r+1)).2.2.2.2
  obtain ⟨Y,_,_,M,_,_,_,k,j,_,_,_,_,hOver,_,weak⟩ := hk r label
  obtain ⟨_,_,extend⟩ := step P J laws
  let W := additivePi (r+1) X x
  let b := Module.finBasis ℚ (W →ₗ[ℚ] ℚ)
  obtain ⟨_,_,_,D,N,F,_,_,_,⟨e,he⟩,high,quasi,eq⟩ :=
    extend W _ b r Y M _ _ (q (r+1)) k.map j weak hOver L low
  refine ⟨⟨D.T,N,F,quasi⟩,D.l,high,⟨?_⟩,?_,eq⟩
  · have := low (r+2) le_rfl
    letI : Unique (L.minimal.V (r+2)) := uniqueOfSubsingleton 0
    let c := b.reindex (Equiv.subtypeUnivEquiv (p := fun _ => r+2 = r+2) (fun _ => rfl)).symm
    exact ((e (r+2)).symm.trans LinearEquiv.uniqueProd).trans c.repr.symm
  · intro i hi
    have := noLetters (Fin (Module.finrank ℚ (W →ₗ[ℚ] ℚ))) hi.ne
    let : Unique (V (Fin (Module.finrank ℚ (W →ₗ[ℚ] ℚ))) (r+2) i) := uniqueOfSubsingleton 0
    refine ⟨LinearEquiv.prodUnique.symm.trans (e i),fun v => ?_⟩
    simpa using he i v 0

end JointTopology.Homotopy.HMinimalStage
