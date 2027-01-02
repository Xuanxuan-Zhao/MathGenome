import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC02_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Operators
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.C02_02
open Operators C01_04 C01_05 Realization
open scoped ComplexConjugate
open private ip symmIP adjBlock addIP zeroIP ipZero extendOp coords Good Emb from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
set_option maxHeartbeats 1800000

private lemma closedSummand {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : U → H) (decomp : ∀ z, ∃ x, ∀ y, inner ℂ (D y) (z - D x) = 0) :
    IsClosed (Set.range D) := by
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨x,hx⟩ := decomp z
  have h : inner ℂ z (z - D x) = 0 :=
    closure_minimal (t := {w | inner ℂ w (z - D x) = 0})
      (show Set.range D ⊆ _ by rintro _ ⟨y,rfl⟩; exact hx y)
      (isClosed_eq (by fun_prop) continuous_const) hz
  refine ⟨x,Eq.symm (sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp ?_))⟩
  rw [inner_sub_left,h,hx,sub_self]

private lemma restrictMap {V H : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : V →ₗ[ℂ] H) (hj : Function.Injective j) (T : H →L[ℂ] H)
    (h : ∀ f, ∃ u, T (j f) = j u) :
    ∃ g : Module.End ℂ V, ∀ f, T (j f) = j (g f) := by
  choose g hg using h
  exact ⟨{ toFun := g
           map_add' := by intros; apply hj; simp only [← hg,map_add]
           map_smul' := by intros; apply hj; simp only [RingHom.id_apply,← hg,map_smul] },hg⟩

variable {M : Manifold} {n : ℕ} {C : FirstOrderComplex M ℂ n} {A : C.Adjoints}
    (hM : Closed M) (ν : Sobolev.DensityMeasure A.density) (P : Parts C)

include hM ν P in
private lemma harmonicZero (i : Fin n) (f) (hf : f ∈ C.harmonic A i) :
    block C.d i (nextDeg i) f = 0 ∧ C.adjointBlock A (prev i) i f = 0 := by
  have h : ip ν (A.metric i) (C.laplacian A i f) f = 0 := by
    rw [show C.laplacian A i f = 0 from hf,zeroIP]
  simp only [FirstOrderComplex.laplacian,LinearMap.add_apply,LinearMap.comp_apply,addIP hM] at h
  rw [adjBlock hM,symmIP ν _ (C.adjointBlock A i _ _),← adjBlock hM ν i (nextDeg i)] at h
  have hr := congrArg Complex.re h
  rw [Complex.add_re,Complex.conj_re,Complex.zero_re] at hr
  have hu := positivePair hM ν (A.metric (prev i)) (P (prev i)) (C.adjointBlock A (prev i) i f)
  have hv := positivePair hM ν (A.metric (nextDeg i)) (P (nextDeg i)) (block C.d i (nextDeg i) f)
  unfold ip at hr
  have hz := (add_eq_zero_iff_of_nonneg hu.1 hv.1).mp hr
  have aux (k : Fin n) (u : (C.B k).sections) (he : (ip ν (A.metric k) u u).re = 0) :
      u = 0 := by
    apply (positivePair hM ν (A.metric k) (P k) u).2
    change ip ν (A.metric k) u u = 0
    have hi := congrArg Complex.im (symmIP ν (A.metric k) u u)
    rw [Complex.conj_im] at hi
    exact Complex.ext he (by rw [Complex.zero_im]; linarith)
  exact ⟨aux _ _ hz.2,aux _ _ hz.1⟩

include hM in
private lemma degree (hell : C.Elliptic) (X : Scale C A P 1) (Y : Scale C A P 0)
    (i : Fin n) :
    ∃ g p, splitting C A ν X Y i g p ∧ ∀ u, p (block C.d (prev i) i u) = 0 := by
  obtain ⟨Z⟩ := Sobolev.Scale.model_exists (d := A.density) hM (P i) 2
  obtain ⟨e,j,hj⟩ := Realization.coordinates hM ν (A.metric i) (Y i)
  obtain ⟨I,L,T,hin,_,inc,ext,_,_,_,_,_,π,G,mem,orth,_,kill,lg,gl,sm⟩ :=
    C02_01.green hM C hell A ν i Z (Y i) e j hj
  have ji : Function.Injective j := fun _ _ h => hj.1.1 (congrArg e.symm h)
  obtain ⟨g,hg⟩ := restrictMap j ji (I.comp G) sm
  change ∀ f, I (G (j f)) = j (g f) at hg
  have pm (f) : ∃ u, π (j f) = j u := by
    obtain ⟨u,_,hu⟩ := mem (j f)
    exact ⟨u,hu.symm⟩
  obtain ⟨p,hp⟩ := restrictMap j ji π pm
  have ph (f) : p f ∈ C.harmonic A i := by
    obtain ⟨u,hu,he⟩ := mem (j f)
    rwa [← ji (he.trans (hp f))]
  obtain ⟨a,ha⟩ := coords hM ν X
  obtain ⟨W⟩ := Sobolev.Scale.model_exists (d := A.density) hM (P i) (-2)
  obtain ⟨U⟩ := dualData hM ν (A.metric i) Z W
  have ia (f) : I (U.j f) = j f := by
    apply e.symm.injective
    symm
    apply (hj.1.2.2 f _).mp
    rw [inc]
    exact (U.hj.2.2 f _).mpr rfl
  have la (f) : L (U.j f) = j (C.laplacian A i f) := by
    apply e.symm.injective
    exact ((hj.1.2.2 _ _).mp (ext f _ ((U.hj.2.2 f _).mpr rfl))).symm
  have de : ∃ D : (X (prev i)).V →L[ℂ] (Y i).V,
      ∀ f, D (a (prev i) f) = j (block C.d (prev i) i f) := by
    unfold block
    split
    · obtain ⟨R,hR⟩ := extendOp hM (by norm_num) ν (ha (prev i)) hj.1 (C.d (prev i) i ‹_›)
      exact ⟨e.toContinuousLinearMap.comp R,fun f => by
        rw [ContinuousLinearMap.comp_apply,hR]; exact e.apply_symm_apply _⟩
    · exact ⟨0,by simp⟩
  have se : ∃ S : (X (nextDeg i)).V →L[ℂ] (Y i).V,
      ∀ f, S (a (nextDeg i) f) = j (C.adjointBlock A i (nextDeg i) f) := by
    unfold FirstOrderComplex.adjointBlock
    split
    · obtain ⟨R,hR⟩ := extendOp hM (by norm_num) ν (ha (nextDeg i)) hj.1 (A.starD i (nextDeg i) ‹_›)
      exact ⟨e.toContinuousLinearMap.comp R,fun f => by
        rw [ContinuousLinearMap.comp_apply,hR]; exact e.apply_symm_apply _⟩
    · exact ⟨0,by simp⟩
  obtain ⟨D,hd⟩ := de
  obtain ⟨S,hs⟩ := se
  have dh (h) (hh : h ∈ C.harmonic A i) (x) : inner ℂ (D x) (j h) = 0 := by
    refine (ha (prev i)).2.1.induction_on (p := fun x => inner ℂ (D x) (j h) = 0)
      x (isClosed_eq (by fun_prop) continuous_const) ?_
    intro f
    rw [hd,hj.2]
    change ip ν _ _ _ = 0
    rw [symmIP,adjBlock hM,(harmonicZero hM ν P i h hh).2,ipZero,map_zero]
  have sh (h) (hh : h ∈ C.harmonic A i) (y) : inner ℂ (S y) (j h) = 0 := by
    refine (ha (nextDeg i)).2.1.induction_on (p := fun y => inner ℂ (S y) (j h) = 0)
      y (isClosed_eq (by fun_prop) continuous_const) ?_
    intro f
    rw [hs,hj.2]
    change ip ν _ _ _ = 0
    rw [← adjBlock hM,(harmonicZero hM ν P i h hh).1,zeroIP]
  have ds (x y) : inner ℂ (D x) (S y) = 0 := by
    refine (ha (prev i)).2.1.induction_on (p := fun x => inner ℂ (D x) (S y) = 0)
      x (isClosed_eq (by fun_prop) continuous_const) ?_
    intro f
    rw [hd]
    refine (ha (nextDeg i)).2.1.induction_on
      (p := fun y => inner ℂ (j (block C.d (prev i) i f)) (S y) = 0)
      y (isClosed_eq (by fun_prop) continuous_const) ?_
    intro v
    rw [hs,hj.2]
    change ip ν _ _ _ = 0
    rw [symmIP,← adjBlock hM,← LinearMap.comp_apply,C.square,LinearMap.zero_apply,zeroIP,map_zero]
  have de2 : ∃ R : Z.V →L[ℂ] (X (prev i)).V,
      ∀ f, R (U.j f) = a (prev i) (C.adjointBlock A (prev i) i f) := by
    unfold FirstOrderComplex.adjointBlock
    split
    · exact extendOp hM (by norm_num) ν U.hj (ha (prev i)) _
    · exact ⟨0,by simp⟩
  have se2 : ∃ R : Z.V →L[ℂ] (X (nextDeg i)).V,
      ∀ f, R (U.j f) = a (nextDeg i) (block C.d i (nextDeg i) f) := by
    unfold block
    split
    · exact extendOp hM (by norm_num) ν U.hj (ha (nextDeg i)) _
    · exact ⟨0,by simp⟩
  obtain ⟨R,hr⟩ := de2
  obtain ⟨Q,hq⟩ := se2
  have lap (z) : L z = D (R z) + S (Q z) := by
    refine U.hj.2.1.induction_on (p := fun z => L z = D (R z) + S (Q z)) z
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro f
    rw [la,hr,hq,hd,hs,← map_add]
    rfl
  have dec (z) : ∃ h ∈ C.harmonic A i, ∃ x y, z = j h + D x + S y := by
    obtain ⟨h,hh,he⟩ := mem z
    exact ⟨h,hh,R (G z),Q (G z),by rw [add_assoc,← lap,lg,he]; abel⟩
  refine ⟨g,p,⟨e,j,a _,a _,D,S,hj,ha _,ha _,hd,hs,dh,sh,ds,dec,?_,?_,ph,?_,?_,?_⟩,?_⟩
  · apply closedSummand
    intro z
    obtain ⟨h,hh,x,y,rfl⟩ := dec z
    exact ⟨x,fun t => by rw [inner_sub_right,inner_add_right,inner_add_right,dh h hh,ds]; abel⟩
  · apply closedSummand
    intro z
    obtain ⟨h,hh,x,y,rfl⟩ := dec z
    refine ⟨y,fun t => ?_⟩
    rw [add_sub_cancel_right,inner_add_right,sh h hh,inner_eq_zero_symm.mpr (ds x t),add_zero]
  · intro h hh
    apply ji
    rw [← hg,kill _ ⟨h,hh,rfl⟩,map_zero,map_zero]
  · intro f
    apply ji
    rw [← hg,← la,gl,ia,hp,map_sub]
  · intro f
    have eq := lg (j f)
    rw [hin ((hg f).trans (ia _).symm),la,hp] at eq
    have he := ji (eq.trans (map_sub j f (p f)).symm)
    rw [add_assoc,show block C.d (prev i) i (C.adjointBlock A (prev i) i (g f)) +
        C.adjointBlock A i (nextDeg i) (block C.d i (nextDeg i) (g f)) =
        C.laplacian A i (g f) from rfl,he]; abel
  · intro u
    let f := block C.d (prev i) i u
    have ho := orth (j f) (j (p f)) ⟨p f,ph f,rfl⟩
    have hd' := dh _ (ph f) (a (prev i) u)
    rw [hd] at hd'
    rw [hp,inner_sub_left,hd',zero_sub,neg_eq_zero,inner_self_eq_zero] at ho
    exact ji (ho.trans (map_zero j).symm)

private lemma commuteLap (i : Fin n) (u : (C.B i).sections) :
    C.laplacian A (nextDeg i) (block C.d i (nextDeg i) u) =
      block C.d i (nextDeg i) (C.laplacian A i u) := by
  by_cases h : i.val + 1 < n
  · have eq : prev (nextDeg i) = i := by
      rw [nextDeg,dite_eq_left h]
      exact Fin.ext (by simp [prev])
    have sq := C.square (nextDeg i)
    rw [eq] at sq
    simp only [FirstOrderComplex.laplacian,LinearMap.add_apply,LinearMap.comp_apply,map_add]
    rw [eq,← LinearMap.comp_apply (block C.d (nextDeg i) (nextDeg (nextDeg i))) (block C.d i (nextDeg i)),sq,LinearMap.zero_apply,map_zero,add_zero,
      ← LinearMap.comp_apply (block C.d i (nextDeg i)) (block C.d (prev i) i),
      C.square,LinearMap.zero_apply,zero_add]
  · rw [nextDeg,dite_eq_right h]
    simp [block]

theorem hodge : result := by
  intro M hM n C hell A ν P X Y
  choose g p split kill using degree hM ν P hell X Y
  have basic (i) :
      (∀ f, p i f ∈ C.harmonic A i) ∧
      (∀ f, g i (C.laplacian A i f) = f - p i f) ∧
      ∀ f, C.laplacian A i (g i f) = f - p i f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ph,_,gl,dec⟩ := split i
    refine ⟨ph,gl,fun f => ?_⟩
    have e := dec f
    rw [add_assoc] at e
    change f = p i f + C.laplacian A i (g i f) at e
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e.symm)
  have kd (i) (u : (C.B i).sections) :
      p (nextDeg i) (block C.d i (nextDeg i) u) = 0 := by
    by_cases h : i.val + 1 < n
    · have eq : prev (nextDeg i) = i := by
        rw [nextDeg,dite_eq_left h]
        exact Fin.ext (by simp [prev])
      have k := kill (nextDeg i)
      rw [eq] at k
      exact k u
    · rw [nextDeg,dite_eq_right h]
      simp [block]
  have comm (i) (f : (C.B i).sections) :
      block C.d i (nextDeg i) (g i f) = g (nextDeg i) (block C.d i (nextDeg i) f) := by
    have e := (basic (nextDeg i)).2.1 (block C.d i (nextDeg i) (g i f))
    rw [commuteLap,(basic i).2.2,map_sub,
      (harmonicZero hM ν P i _ ((basic i).1 f)).1,sub_zero,kd,sub_zero] at e
    exact e.symm
  refine ⟨g,p,fun i => ⟨split i,comm i,?_⟩⟩
  intro f hf
  refine ⟨p i f,⟨(basic i).1 f,?_⟩,?_⟩
  · refine ⟨C.adjointBlock A (prev i) i (g i f),?_⟩
    have e := (basic i).2.2 f
    simp only [FirstOrderComplex.laplacian,LinearMap.add_apply,LinearMap.comp_apply,
      comm,show block C.d i (nextDeg i) f = 0 from hf,map_zero,add_zero] at e
    exact e
  · rintro h ⟨hh,u,hu⟩
    have e := (basic i).2.1 h
    rw [show C.laplacian A i h = 0 from hh,map_zero] at e
    have k := kill i u
    rw [hu,map_sub,sub_eq_zero] at k
    exact (sub_eq_zero.mp e.symm).trans k.symm

end IndexGeometry.GEO12.C02_02
