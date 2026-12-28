import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_17
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMinimalStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMinimalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMinimalRigid

noncomputable section
namespace JointTopology.Homotopy.C5_17
open PL PL.Step HFreeAlgebra HMinimalRigid
universe u v w
set_option maxHeartbeats 800000
variable {A : CDGA.{w}} {B : CDGA.{u}}

structure Stage (A : CDGA.{w}) (k : ℕ) where
  B : CDGA.{u}
  m : Minimal B
  f : CDGA.Hom B A
  good : PartialModel m f (k+2)

structure Link {k : ℕ} (s : Stage.{u,w} A k) (t : Stage.{u,w} A (k+1)) where
  j : CDGA.Hom s.B t.B
  over : ∀ x, t.f.toAlgHom (j.toAlgHom x) = s.f.toAlgHom x
  e : ∀ i, i < k+2 → s.m.V i ≃ₗ[ℚ] t.m.V i
  compat : ∀ i h x, j.toAlgHom (gen s.m i x) = gen t.m i (e i h x)

theorem advance (fin : ∀ i, FiniteDimensional ℚ (A.cohomologyGrade i))
    {k} (s : Stage.{u,w} A k) : ∃ t, Nonempty (Link s t) := by
  obtain ⟨C,N,g,j,h,_,o,e⟩ := step s.m s.f (k+2) (by omega) fin s.good
  choose E he using e
  exact ⟨⟨C,N,g,h⟩,⟨⟨j,o,E,he⟩⟩⟩

abbrev emptyV (_ : ℕ) := Fin 0 → ULift.{u} ℚ

theorem start (h : ConnectedCohomology A) : Nonempty (Stage.{u,w} A 0) := by
  let V := emptyV.{u}
  let T := plain V
  let m : Minimal T := {
    V := V
    low := fun _ _ => inferInstance
    e := AlgEquiv.refl
    graded := fun _ _ => Iff.rfl
    decomposable := fun _ _ => zero_mem _ }
  obtain ⟨F,hF,dF⟩ := gradedLift V A (fun _ => 0) (fun _ _ => zero_mem _)
  let f : CDGA.Hom T A := ⟨F,fun h => dF _ _ h,chainGen m A F dF A.d (cdgaDiff A)
    (by
      intro i x
      change F 0 = A.d (F (generator V i x))
      rw [hF,map_zero]
      exact (map_zero A.d).symm)⟩
  have scalar (x : T) : ∃ r : ℚ, algebraMap ℚ T r = x := by
    let G := (Algebra.ofId ℚ T).comp
      (universal V ℚ (fun _ => 0) (by simp)).choose
    have eq : G = AlgHom.id ℚ T := by
      apply gen_ext V
      intro i y
      rw [Subsingleton.elim y 0,map_zero,map_zero,map_zero]
    exact ⟨_,DFunLike.congr_fun eq x⟩
  refine ⟨⟨T,m,f,fun i => ?_,fun i _ => ?_,?_,?_⟩⟩
  · change FiniteDimensional ℚ (emptyV i)
    infer_instance
  · change Subsingleton (emptyV i)
    infer_instance
  · intro i _ x _ _ he
    obtain ⟨r,rfl⟩ := scalar x
    rw [AlgHom.commutes] at he
    have z := (h.1 0 (zero_mem _) (map_zero _)).unique
      (y₁ := -r) (y₂ := 0) (by simpa using he) ⟨0,by simp⟩
    have : r = 0 := neg_eq_zero.mp z
    exact ⟨0,by rw [this,map_zero,map_zero]⟩
  · intro i hi a ha da
    interval_cases i
    · obtain ⟨r,hr,_⟩ := h.1 a ha da
      refine ⟨algebraMap ℚ T r,?_,rfl,by rw [AlgHom.commutes]; exact hr⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _)
    · exact ⟨0,zero_mem _,map_zero _,by rw [map_zero,sub_zero]; exact h.2 a ha da⟩

theorem extMin (m : Minimal B) {R : Type*} [Ring R] [Algebra ℚ R]
    {F G : B →ₐ[ℚ] R} (h : ∀ i x, F (gen m i x) = G (gen m i x)) (a : B) : F a = G a := by
  obtain ⟨x,rfl⟩ := m.e.surjective a
  exact DFunLike.congr_fun (gen_ext m.V (F := F.comp m.e.toAlgHom)
    (G := G.comp m.e.toAlgHom) h) x

theorem embed (m : Minimal B) (V : ℕ → Type v) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℚ (V i)] (lowV : ∀ i, i < 2 → Subsingleton (V i))
    (n : ℕ) (high : ∀ i, n ≤ i → Subsingleton (m.V i))
    (e : ∀ i, i < n → V i ≃ₗ[ℚ] m.V i) :
    ∃ J : B →ₐ[ℚ] Lambda V, Function.Injective J ∧
      (∀ i a, a ∈ B.grade i → J a ∈ lambdaGrade V i) ∧
      (∀ i (h : i < n) x, J (gen m i (e i h x)) = generator V i x) ∧
      ∀ i, i < n → ∀ a ∈ lambdaGrade V i, ∃ b ∈ B.grade i, J b = a := by
  let l (i) : m.V i →ₗ[ℚ] Lambda V :=
    if h : i < n then (generator V i).comp (e i h).symm.toLinearMap else 0
  let r (i) : V i →ₗ[ℚ] B :=
    if h : i < n then (gen m i).comp (e i h).toLinearMap else 0
  obtain ⟨F,hF,dF⟩ := gradedLift m.V (plain V) l (by
    intro i x
    unfold l
    split
    · exact gen_mem V i _
    exact zero_mem _)
  obtain ⟨R,hR,dR⟩ := gradedLift V B r (by
    intro i x
    unfold r
    split
    · exact genGrade m i _
    exact zero_mem _)
  let J : B →ₐ[ℚ] Lambda V := F.comp m.e.symm.toAlgHom
  have hj (i) (h : i < n) x : J (gen m i (e i h x)) = generator V i x := by
    change F (m.e.symm (m.e _)) = _
    rw [m.e.symm_apply_apply,hF]
    simp [l,h]
  have hr (i) (h : i < n) x : R (generator V i x) = gen m i (e i h x) := by
    rw [hR]
    simp [r,h]
  have inv : Function.LeftInverse R J := by
    apply extMin m (F := R.comp J) (G := AlgHom.id ℚ B)
    intro i x
    by_cases h : i < n
    · obtain ⟨y,rfl⟩ := (e i h).surjective x
      rw [AlgHom.comp_apply,hj i h,hr i h]
      rfl
    have := high i (by omega)
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]
  refine ⟨J,inv.injective,?_,hj,?_⟩
  · intro i a ha
    exact dF i _ ((m.graded _ _).mp (by simpa using ha : m.e (m.e.symm a) ∈ B.grade i))
  intro i hi a ha
  refine ⟨R a,dR i a ha,?_⟩
  let p : Minimal (plain V) := ⟨V,lowV,AlgEquiv.refl,fun _ _ => Iff.rfl,fun _ _ => zero_mem _⟩
  apply MinimalCompare.propagate (P := fun z : plain V => J (R z) = z) _ p n _ ha hi
  · constructor
    · simp
    · simp
    · intros; rw [map_add,map_add]; congr 1
    · intros; rw [map_smul,map_smul]; congr 1
    · intros; rw [map_mul,map_mul]; congr 1
  · intro j h x
    change J (R (generator V j x)) = generator V j x
    rw [hr j h,hj j h]

structure Tower (A : CDGA.{w}) where
  s : ∀ k, Stage.{u,w} A k
  link : ∀ k, Link (s k) (s (k+1))

namespace Tower
variable (t : Tower.{u,w} A)

abbrev V (i : ℕ) := (t.s (i-1)).m.V i

def coord (i k : ℕ) (h : i < k+2) : t.V i ≃ₗ[ℚ] (t.s k).m.V i :=
  Nat.leRec (motive := fun k _ => t.V i ≃ₗ[ℚ] (t.s k).m.V i)
    (LinearEquiv.refl ℚ (t.V i))
    (fun {k} hk e => e.trans ((t.link k).e i (by omega))) (show i-1 ≤ k by omega)

theorem coord_next (i k : ℕ) (h : i < k+2) (x : t.V i) :
    t.coord i (k+1) (by omega) x = (t.link k).e i h (t.coord i k h x) := by
  unfold coord
  rw [Nat.leRec_succ _ _ (show i-1 ≤ k by omega)]
  rfl

theorem lowV (i : ℕ) (h : i < 2) : Subsingleton (t.V i) := (t.s _).m.low i h

abbrev emb (k : ℕ) := embed (t.s k).m t.V t.lowV (k+2) (t.s k).good.2.1 (fun i h => t.coord i k h)
abbrev J (k : ℕ) := (t.emb k).choose

abbrev letter (i k : ℕ) (h : i < k+2) :=
  (gen (t.s k).m i).comp (t.coord i k h).toLinearMap

lemma letter_next (i k : ℕ) (h : i < k+2) (x : t.V i) :
    t.letter i (k+1) (by omega) x = (t.link k).j.toAlgHom (t.letter i k h x) := by
  change gen _ _ (t.coord _ _ _ _) = (t.link k).j.toAlgHom (gen _ _ _)
  rw [t.coord_next i k h,(t.link k).compat i h]
  rfl

lemma Jletter (i k : ℕ) (h : i < k+2) (x : t.V i) :
    t.J k (t.letter i k h x) = generator t.V i x :=
  (t.emb k).choose_spec.2.2.1 i h x

lemma Jgrade (k i) (x) (h : x ∈ (t.s k).B.grade i) : t.J k x ∈ lambdaGrade t.V i :=
  (t.emb k).choose_spec.2.1 i x h

lemma onLetters (k) (P : (t.s k).B → Prop) (z : P 0)
    (l : ∀ i h x, P (t.letter i k h x)) : ∀ i x, P (gen (t.s k).m i x) := by
  intro i x
  by_cases h : i < k+2
  · obtain ⟨y,rfl⟩ := (t.coord i k h).surjective x
    exact l i h y
  have := (t.s k).good.2.1 i (by omega)
  rw [Subsingleton.elim x 0,map_zero]
  exact z

lemma Jnext (k) (x) : t.J (k+1) ((t.link k).j.toAlgHom x) = t.J k x := by
  apply extMin (t.s k).m (F := (t.J (k+1)).comp (t.link k).j.toAlgHom) (G := t.J k) _ x
  apply t.onLetters k (fun a => ((t.J (k+1)).comp (t.link k).j.toAlgHom) a = t.J k a)
    (by simp)
  intro i h y
  rw [AlgHom.comp_apply,← t.letter_next i k h,t.Jletter,t.Jletter]

def delta (i) := (t.J (i-1)).toLinearMap.comp
  ((t.s (i-1)).B.d.comp (t.letter i (i-1) (by omega)))

def imageGen (i) := (t.s (i-1)).f.toAlgHom.toLinearMap.comp (t.letter i (i-1) (by omega))

lemma stable (i k) (h : i < k+2) (x : t.V i) :
    t.J k ((t.s k).B.d (t.letter i k h x)) = t.delta i x ∧
    (t.s k).f.toAlgHom (t.letter i k h x) = t.imageGen i x := by
  have hk : i-1 ≤ k := by omega
  induction k, hk using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ k hk ih =>
    rw [t.letter_next i k (by omega),← (t.link k).j.chain,t.Jnext,(t.link k).over]
    exact ih (by omega)

include t in
theorem build :
    ∃ (C : CDGA.{u}) (m : Minimal C) (f : CDGA.Hom C A),
      (∀ i, FiniteDimensional ℚ (m.V i)) ∧ (∀ i, Inj f i) ∧ ∀ i, Onto f i := by
  have deg (i) (x : t.V i) : t.delta i x ∈ lambdaGrade t.V (i+1) :=
    t.Jgrade _ _ _ ((t.s (i-1)).B.degree (genGrade (t.s (i-1)).m i _))
  obtain ⟨D,⟨hd,hg,hs⟩,_⟩ := extension t.V t.delta deg
  have chain (k) (a) : t.J k ((t.s k).B.d a) = D (t.J k a) := by
    apply chainGen (t.s k).m (plain t.V) (t.J k) (t.Jgrade k) D hd _ a
    apply t.onLetters k (fun b => t.J k ((t.s k).B.d b) = D (t.J k b)) (by simp)
    intro i h x
    rw [t.Jletter,hg]
    exact (t.stable i k h x).1
  have sq : ∀ a, D (D a) = 0 := by
    apply hs
    intro i x
    rw [← (t.stable i (i-1) (by omega) x).1,← chain,CDGA.square,map_zero]
  let C : CDGA.{u} := {
    Carrier := Lambda t.V
    grade := lambdaGrade t.V
    comm := gradedComm t.V
    d := D
    degree := fun h => hd.1 _ _ h
    square := sq
    leibniz := leibnizAll t.V D hd }
  have dec (i) (x : t.V i) : D (generator t.V i x) ∈ Dec C i := by
    rw [hg,← (t.stable i (i-1) (by omega) x).1]
    exact mapDec (A := C) (t.J _) (t.Jgrade _) ((t.s (i-1)).m.decomposable i _)
  let m : Minimal C := ⟨t.V,t.lowV,AlgEquiv.refl,fun _ _ => Iff.rfl,dec⟩
  obtain ⟨F,hF,dF⟩ := gradedLift t.V A t.imageGen (fun i x =>
    (t.s (i-1)).f.graded (genGrade (t.s (i-1)).m i _))
  have over (k) (x) : F (t.J k x) = (t.s k).f.toAlgHom x := by
    apply extMin (t.s k).m (F := F.comp (t.J k)) (G := (t.s k).f.toAlgHom) _ x
    apply t.onLetters k (fun b => (F.comp (t.J k)) b = (t.s k).f.toAlgHom b) (by simp)
    intro i h y
    rw [AlgHom.comp_apply,t.Jletter,hF,(t.stable i k h y).2]
  have cf : ∀ a, F (D a) = A.d (F a) := by
    apply chainGen m A F dF A.d (cdgaDiff A)
    intro i x
    change F (D (generator t.V i x)) = A.d (F (generator t.V i x))
    rw [hg,hF,← (t.stable i (i-1) (by omega) x).1,over,CDGA.Hom.chain,
      (t.stable i (i-1) (by omega) x).2]
  let f : CDGA.Hom C A := ⟨F,fun h => dF _ _ h,cf⟩
  refine ⟨C,m,f,fun i => (t.s (i-1)).good.1 i,?_,?_⟩
  · intro i x hx dx he
    obtain ⟨b,hb,rfl⟩ := (t.emb i).choose_spec.2.2.2 i (by omega) x hx
    change D (t.J i b) = 0 at dx
    change Exact A (F (t.J i b)) at he
    rw [over] at he
    have db := (t.emb i).choose_spec.1 (show t.J i ((t.s i).B.d b) = t.J i 0 by
      rw [chain,dx,map_zero])
    obtain ⟨a,ha⟩ := (t.s i).good.2.2.1 i (by omega) b hb db he
    exact ⟨t.J i a,show D (t.J i a) = _ by rw [← chain,ha]⟩
  · intro i a ha da
    obtain ⟨b,hb,db,he⟩ := (t.s i).good.2.2.2 i (by omega) a ha da
    refine ⟨t.J i b,t.Jgrade i i b hb,?_,?_⟩
    · change D (t.J i b) = 0
      rw [← chain,db,map_zero]
    change Exact A (a - F (t.J i b))
    rw [over]
    exact he
end Tower

lemma cyclePart (x : A) (dx : A.d x = 0) (i : ℕ) : A.d (part A i x) = 0 := by
  have e := part_d (A := A) (i+1) x
  simpa [dx,part_zero] using e.symm

lemma quasi (f : CDGA.Hom B A) (inj : ∀ i, Inj f i) (sur : ∀ i, Onto f i) :
    f.IsQuasiIso := by
  classical
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk A.boundaries (f.onCycles x) = 0 at hz
    obtain ⟨y,hy⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hz
    change A.d y = f.toAlgHom x.val at hy
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have each (i) : Exact B (part B i x.val) := by
      apply inj i _ (part_mem _ _) (cyclePart _ x.property i)
      rw [← part_map,← hy,part_d]
      split
      · exact ⟨0,map_zero _⟩
      exact ⟨_,rfl⟩
    unfold Exact at each
    choose b hb using each
    exact ⟨∑ i ∈ (DirectSum.decompose B.grade x.val).support, b i, by
      rw [map_sum]
      simp_rw [hb]
      exact DirectSum.sum_support_decompose B.grade x.val⟩
  · intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    have each (i) := sur i _ (part_mem i x.val) (cyclePart _ x.property i)
    choose b _ db he using each
    unfold Exact at he
    choose y hy using he
    let s := (DirectSum.decompose A.grade x.val).support
    let c : B.cycles := ⟨∑ i ∈ s, b i,show B.d (∑ i ∈ s, b i) = 0 by simp [map_sum,db]⟩
    refine ⟨Ideal.Quotient.mk B.boundaries c,?_⟩
    symm
    change Ideal.Quotient.mk A.boundaries x = Ideal.Quotient.mk A.boundaries (f.onCycles c)
    apply Ideal.Quotient.eq.mpr
    refine ⟨∑ i ∈ s, y i,?_⟩
    change A.d _ = x.val - f.toAlgHom (∑ i ∈ s, b i)
    rw [map_sum,map_sum]
    simp_rw [hy]
    rw [Finset.sum_sub_distrib,show ∑ i ∈ s, part A i x.val = x.val from
      DirectSum.sum_support_decompose A.grade x.val]

/-- Detect a generator by sending it to a square-zero endomorphism. -/
theorem genInj (V : ℕ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (i : ℕ) : Function.Injective (generator V i) := by
  let W := ℚ × V i
  let l : V i →ₗ[ℚ] Module.End ℚ W := {
    toFun := fun x => {
      toFun := fun p => (0,p.1 • x)
      map_add' := by rintro ⟨a,b⟩ ⟨c,d⟩; change (0,(a+c) • x) = (0+0,a • x+c • x); rw [add_smul,zero_add]
      map_smul' := by rintro r ⟨a,b⟩; change (0,(r*a) • x) = (r • (0:ℚ),r • a • x); rw [smul_zero,mul_smul] }
    map_add' := by intros; ext <;> simp [smul_add]
    map_smul' := by intros; ext <;> simp [smul_smul,mul_comm] }
  let g : ∀ j, V j →ₗ[ℚ] Module.End ℚ W := Function.update (fun _ => 0) i l
  have zero (j k) (x : V j) (y : V k) : g j x * g k y = 0 := by
    by_cases h : j = i
    · subst j
      by_cases e : k = i
      · subst k
        simp only [g,Function.update_self]
        ext <;> simp [l]
      simp [g,e]
    simp [g,h]
  obtain ⟨F,hF,_⟩ := universal V (Module.End ℚ W) g (by intros; rw [zero,zero,smul_zero])
  intro x y h
  have a := congrArg F h
  rw [hF,hF] at a
  simpa [g,l] using congrArg (fun f : Module.End ℚ W => (f (1,0)).2) a

theorem finiteOfIso (m : Minimal B) (f : CDGA.Hom B A)
    (hf : Function.Injective f.toAlgHom) (i) [FiniteDimensional ℚ (A.grade i)] :
    FiniteDimensional ℚ (m.V i) := by
  let l := (f.toAlgHom.toLinearMap.comp (gen m i)).codRestrict (A.grade i)
    (fun x => f.graded (genGrade m i x))
  apply FiniteDimensional.of_injective (V₂ := ↥(A.grade i)) l
  intro x y e
  exact genInj m.V i (m.e.injective (hf (congrArg Subtype.val e)))

theorem minimalModel : minimalModelSpec.{u,v,w} := by
  intro A h fin
  obtain ⟨s₀⟩ := start.{u,w} h
  let s : ∀ k, Stage.{u,w} A k :=
    Nat.rec (motive := fun k => Stage.{u,w} A k) s₀ (fun _ a => (advance fin a).choose)
  let t : Tower.{u,w} A := ⟨s,fun k => Classical.choice (advance fin (s k)).choose_spec⟩
  obtain ⟨C,m,f,small,inj,sur⟩ := t.build
  let N : Model.{u,w} A := ⟨C,m,f,quasi f inj sur⟩
  refine ⟨⟨N⟩,?_,?_⟩
  · intro M i
    obtain ⟨p,hp,_⟩ := MinimalCompare.comparison A M N
    obtain ⟨q,hq,_⟩ := (rigidity M.minimal N.minimal p hp).1
    have : FiniteDimensional ℚ (N.source.grade i) := pieceFinite m small i
    exact finiteOfIso M.minimal p hq.injective i
  · intro M L
    obtain ⟨p,hp,_⟩ := MinimalCompare.comparison A M L
    exact ⟨p,(rigidity M.minimal L.minimal p hp).1⟩

end JointTopology.Homotopy.C5_17
