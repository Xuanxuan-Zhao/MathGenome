import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.TaylorJet
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
namespace FourVolumes.EQ01.C01_01
open Spatial.Spec Symbols.Spec
variable {n N M m : ℕ}

theorem fieldTest : fieldTestType := by
  intro n N M m r Ω D F
  constructor
  · rintro ⟨h,G,H⟩
    exact ⟨h,G,fun x hx u hu => H x hx _ hu⟩
  · rintro ⟨h,G,H⟩
    refine ⟨h,G,?_⟩
    intro x hx z hz
    have e : jet m (TaylorJet.polynomial x z) x = z := TaylorJet.realizes x z
    have a := H x hx (TaylorJet.polynomial x z) (e.symm ▸ hz)
    change F x (jet m _ x) = G x (project h (jet m (TaylorJet.polynomial x z) x)) at a
    rwa [e] at a

private theorem fiber (Ω : Domain n) (I : Index n (m+1) → Fin N → Set ℝ)
    (F : Expression n N M (m+1)) (h : ¬ TopAffects Ω (jetBox I) F)
    (x : Space n) (hx : x ∈ Ω) (y : Jet ℝ n N (m+1)) (hy : y ∈ jetBox I)
    (S : Finset (Index n (m+1) × Fin N)) (z : Jet ℝ n N (m+1)) (hz : z ∈ jetBox I)
    (he : ∀ a j, z a j ≠ y a j → (a,j) ∈ S ∧ a.1.val = m+1) :
    F x z = F x y := by
  classical
  induction S using Finset.induction_on generalizing z with
  | empty =>
    have : z = y := by
      funext a j
      exact of_not_not fun hn => by simpa using (he a j hn).1
    rw [this]
  | @insert p S _ ih =>
    obtain ⟨a,j⟩ := p
    let w : Jet ℝ n N (m+1) := fun b i => if (b,i) = (a,j) then y b i else z b i
    have hw : w ∈ jetBox I := by
      intro b i
      dsimp [w]
      split
      · exact hy b i
      · exact hz b i
    have same (b i) (e : (b,i) ≠ (a,j)) : w b i = z b i := ite_eq_right e
    have ew : F x w = F x y := by
      apply ih w hw
      intro b i hn
      have e : (b,i) ≠ (a,j) := fun eq => hn (ite_eq_left eq)
      rw [same b i e] at hn
      exact ⟨(Finset.mem_insert.mp (he b i hn).1).resolve_left e, (he b i hn).2⟩
    rw [← ew]
    by_cases e : z a j = y a j
    · have : w = z := by
        funext b i
        by_cases t : (b,i) = (a,j)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
          exact (ite_eq_left rfl).trans e.symm
        exact same b i t
      rw [this]
    · by_contra ne
      refine h ⟨x,hx,z,hz,w,hw,a,(he a j e).2,j,?_,ne⟩
      intro b i t
      exact (same b i (fun eq => t.elim (· (Prod.mk.inj eq).1) (· (Prod.mk.inj eq).2))).symm

theorem orderCriterion : orderCriterionType := by
  classical
  intro n N M m Ω I F
  constructor
  · intro ho
    by_contra h
    suffices FactorsThrough Ω (jetBox I) F m from Nat.not_succ_le_self m (ho.2 this)
    let π := @project ℝ n N (m+1) m (Nat.le_succ m)
    let R (w : Jet ℝ n N m) (y : Jet ℝ n N (m+1)) := y ∈ jetBox I ∧ π y = w
    let g (w : Jet ℝ n N m) := if e : ∃ y, R w y then e.choose else 0
    refine ⟨Nat.le_succ m,fun x w => F x (g w),?_⟩
    intro x hx z hz
    have ex : ∃ y, R (π z) y := ⟨z,hz,rfl⟩
    have hg : R (π z) (g (π z)) := by simp only [g, dite_eq_left ex]; exact ex.choose_spec
    apply fiber Ω I F h x hx _ hg.1 Finset.univ z hz
    intro a j ne
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra ha
    have lt : a.1.val < m+1 := by omega
    exact ne (congrFun (congrFun hg.2 ⟨⟨a.1.val,lt⟩,a.2⟩) j).symm
  · rintro ⟨x,hx,z,hz,y,hy,a,ha,j,eq,ne⟩
    refine ⟨⟨le_rfl,F,fun _ _ _ _ => rfl⟩,?_⟩
    rintro k ⟨hk,G,H⟩
    by_contra hl
    apply ne
    rw [H x hx z hz,H x hx y hy]
    congr 1
    funext b i
    apply eq
    left
    intro e
    have t := congrArg (fun c : Index n (m+1) => c.1.val) e
    change b.1.val = a.1.val at t
    omega

private theorem blocks {ι : Type} [Fintype ι]
    (L : (ι → Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) :
    ∃ A : ι → Matrix (Fin M) (Fin N) ℝ, ∀ z, L z = ∑ i, (A i).mulVec (z i) := by
  classical
  refine ⟨fun i => LinearMap.toMatrix' (L.comp (LinearMap.single ℝ (fun _ : ι => Fin N → ℝ) i)),?_⟩
  intro z
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.single_apply,
    ← map_sum, Finset.univ_sum_single]

private def assemble {ι : Type} [Fintype ι] (A : ι → Matrix (Fin M) (Fin N) ℝ) :
    (ι → Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ) where
  toFun z := ∑ i, (A i).mulVec (z i)
  map_add' x y := by simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, Matrix.mulVec_smul, RingHom.id_apply, Finset.smul_sum]

theorem classification : classificationType := by
  classical
  intro n N M m Ω D F
  have e : AffineInTop Ω D F ↔ Quasilinear Ω D F := by
    constructor
    · intro h
      unfold AffineInTop at h
      choose! L b H using h
      choose A ha using fun x w => blocks (L x w)
      refine ⟨A,b,?_⟩
      intro x hx z hz
      exact (H x hx _ z hz rfl).trans (congrArg (· + _) (ha x _ _))
    · rintro ⟨A,B,H⟩ x hx w
      refine ⟨assemble (A x w),B x w,?_⟩
      rintro z hz rfl
      exact H x hx z hz
  refine ⟨e,not_congr e,?_⟩
  rintro ⟨A,B,H⟩
  exact ⟨fun x _ => A x,B,H⟩

theorem linearForm : linearFormType := by
  classical
  intro n N M m Ω D F A B c he hb
  choose! L hL using hb
  let T : Jet ℝ n N (m+1) →ₗ[ℝ] (Sym (Fin n) (m+1) → Fin N → ℝ) :=
    ⟨⟨top,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let W : Jet ℝ n N (m+1) →ₗ[ℝ] Jet ℝ n N m :=
    ⟨⟨project (Nat.le_succ m),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  choose P hp using fun x => blocks ((assemble (A x)).comp T + (L x).comp W)
  have h (x) (hx : x ∈ Ω) (z) (hz : z ∈ D) :
      F x z = (∑ i, (P x i).mulVec (z i)) - (-c) x := by
    rw [he x hx z hz,hL x hx _ ⟨z,hz,rfl⟩,← hp x z,Pi.neg_apply,sub_neg_eq_add,← add_assoc]
    rfl
  refine ⟨?_,⟨P,h⟩,?_,P,?_⟩
  · intro x hx
    refine ⟨L x,?_⟩
    intro w hw
    rw [Pi.neg_apply,sub_neg_eq_add,hL x hx w hw]
  · intro hf
    refine ⟨P,?_⟩
    intro x hx z hz
    rw [h x hx z hz,hf x hx]
    rfl
  · intro x hx u hu
    rw [h x hx _ hu,sub_eq_zero]
    rfl

theorem divergence : divergenceType := by
  intro n Ω
  let L : Jet ℝ n n 1 →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := divExpr n 0
      map_add' := by
        intro z y
        funext i
        simp [divExpr,top,Finset.sum_add_distrib]
      map_smul' := by
        intro c z
        funext i
        simp [divExpr,top,Finset.mul_sum] }
  obtain ⟨A,h⟩ := blocks L
  refine ⟨⟨fun _ => A,?_⟩,fun _ _ => rfl⟩
  intro x hx z hz
  rw [Pi.zero_apply, sub_zero]
  exact h z

theorem cancellation : cancellationType := by
  intro Ω p hp
  refine ⟨⟨?_,?_⟩,⟨?_,fun _ _ => Nat.zero_le _⟩,?_⟩
  · let G : Expression 1 1 1 1 := fun _ z _ =>
      (z ⟨1,⟨{0},by simp⟩⟩ 0)^2 + z ⟨0,⟨0,by simp⟩⟩ 0
    refine ⟨by decide,G,?_⟩
    intro x hx z hz
    funext i
    unfold cancelled
    rw [sub_self,zero_add]
    rfl
  · rintro k ⟨hk,G,h⟩
    by_contra hn
    have ek : k = 0 := by omega
    subst k
    let y : Jet ℝ 1 1 2 := fun a _ => (a.1.val : ℝ)
    have e : project hk y = project hk (0 : Jet ℝ 1 1 2) := by
      funext a j
      change (a.1.val : ℝ) = 0
      have ha : a.1.val = 0 := by omega
      rw [ha,Nat.cast_zero]
    have eq := h p hp y (Set.mem_univ _)
    rw [e,← h p hp 0 (Set.mem_univ _)] at eq
    have t := congrFun eq 0
    norm_num [cancelled,y,firstIndex,valueIndex] at t
  · exact ⟨by decide,fun _ z => z ⟨0,⟨0,by simp⟩⟩,fun _ _ _ _ => rfl⟩
  · intro x
    refine ⟨?_,?_,?_⟩
    · have e : jet 2 (fun _ => (0 : Fin 1 → ℝ)) x = 0 := by
        funext a j
        change P102.U4.multiPartial (fun _ : Space 1 => (0 : ℝ)) a.2.val x = 0
        unfold P102.U4.multiPartial
        generalize a.2.val.sort (· ≤ ·) = l
        induction l generalizing x with
        | nil => rfl
        | cons i l ih =>
          rw [P102.U4.partialWord,show P102.U4.partialWord (fun _ : Space 1 => (0 : ℝ)) l =
            (fun _ => 0) from funext ih]
          simp
      rw [e]
      funext i
      simp [cancelled]
    · intro z
      have h (a : Index 1 2) := (hasDerivAt_id' (0 : ℝ)).mul_const (z a 0)
      simpa [cancelled,variation] using! ((h firstIndex).pow 2).add (h valueIndex)
    · intro v
      funext i
      change P102.U4.multiPartial (fun y => v y i) 0 x = v x i
      simp [P102.U4.multiPartial,P102.U4.partialWord]

end FourVolumes.EQ01.C01_01
