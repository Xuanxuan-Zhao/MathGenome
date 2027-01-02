import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixDualIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Bands
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.MatrixDualIncidence
open MatrixDualSpec
open Geometry BandSpec JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy
open JointTopology.LocalDegree JointTopology.ChartSignSpec

variable {d n k : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {D : Type} [TopologicalSpace D] {M : Space} {T : TwoLayer C k} {p : D → C.W.X}

private theorem coords {R V I : Type} [Semiring R] [AddCommMonoid V] [Module R V]
    (b : Module.Basis I R V) (l : Fin n ≃ I) (v : V) (a : Fin n → R) :
    v = ∑ j, a j • b (l j) ↔ ∀ j, b.repr v (l j) = a j := by
  let t := b.reindex l.symm
  have H : t.equivFun.symm a = ∑ j, a j • b (l j) := by
    simp only [Module.Basis.equivFun_symm_apply,t,Module.Basis.reindex_apply,Equiv.symm_symm]
  rw [← H, LinearEquiv.eq_symm_apply]
  simp only [Module.Basis.equivFun_apply,funext_iff,t,Module.Basis.repr_reindex_apply,
    Equiv.symm_symm]

private theorem localInj (k : ℕ) : Function.Injective (pushH k (intoLocal k)) := by
  have center : IsIso (pushH k (intoLocal k)) := by
    have := DiskProduct.diskToLocal ℤ k
    exact (quasiIsoAt_iff_isIso_homologyMap _ (k : ℤ)).mp (by infer_instance :
      QuasiIsoAt (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (intoLocal k)) (k : ℤ))
  exact (asIso (pushH k (intoLocal k))).toLinearEquiv.injective

def count {F : Side T p n M} {i j : Fin n} (X : Cross F i j) : RingOf (deckGroup p) :=
  letI := X.fin.fintype
  ∑ x, MonoidAlgebra.single (X.label x) (X.ε x).val

private theorem sumHits {F : Side T p n M} {i j : Fin n} (X : Cross F i j)
    (g : deckGroup p) {U : Set (Surface k)} [Fintype U] (inc : U ⊆ F.pts i j)
    (hit : ∀ x : F.pts i j, x.val ∈ U ↔ X.label x = g)
    (f : U → ℤ) (hf : ∀ x, f x = (X.ε ⟨x.val,inc x.property⟩).val) :
    ∑ x, f x = (count X).coeff g := by
  classical
  let := X.fin.fintype
  unfold count
  simp only [MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun x _ => (⟨x.val,inc x.property⟩ : F.pts i j))
  · exact fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hit _).mp x.property⟩
  · exact fun _ _ _ _ h => Subtype.ext (congrArg (fun y : F.pts i j => y.val) h)
  · exact fun x hx => ⟨⟨x.val,(hit x).mpr (Finset.mem_filter.mp hx).2⟩,Finset.mem_univ _,rfl⟩
  · exact fun x _ => hf x

/-- Compute in the prescribed lifts. In particular, every forward row
equation using those lifts determines the same signed sum. -/
theorem calculation [ConnectedSpace D] (hp : regularCover p) (hk : 1 ≤ k)
    (F : Side T p n M) (X : ∀ i j, Cross F i j) :
    let R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p)) := Matrix.of fun i j => count (X i j)
    incidenceAt T p R ∧ ∀ A, F.rows A → A = R := by
  classical
  intro R
  obtain ⟨_,_,h,_⟩ := Handles.stages T hp
  obtain ⟨z,c,hz,hc,m,act,b,hb,entries⟩ :=
    Incidence.intersectionMatrix.2.2 T hk hp h F.l F.hl F.o F.ho
  let := m
  let V := range T.upper.old
  let δ := connecting h (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p (bottom T) V)
  let v := fun i => δ (pushH (↑(k+1 : ℕ)) (F.u i) (F.w i))
  have coeff (i j : Fin n) : b.repr (v i) (F.lo j) = R i j := by
    have ha := Incidence.intersectionMatrix.2.1 T (F.hi i) (F.u i) (F.pu i)
    obtain ⟨e,K,hK,vert,py,readout⟩ := entries (F.u i) (F.w i) (F.hw i) (F.att i) ha
    let Y := X i j
    obtain ⟨_,uniq,each⟩ := (readout (F.lo j)).2 Y.f Y.normal Y.α Y.trans
    let γ := fun (x : Surface k) (t : unitInterval) =>
      (K (t,⟨((F.u i).map x.val).val,(F.u i).mapsTo x.property⟩)).val
    have hit (x : F.pts i j) :
        γ x.val 1 ∈ ((Y.label x).val ∘ F.l (F.lo j)) '' belt k (d+1-k) := by
      refine ⟨(Y.r x).val,(Y.r x).property,Eq.symm ?_⟩
      have ct : Continuous (γ x.val) :=
        continuous_subtype_val.comp (hK.1.comp (continuous_id.prodMk continuous_const))
      apply (F.strip j (Y.r x) _ (Y.point x) _ ct (vert x.val) (Y.label x)).mpr
      unfold γ
      rw [hK.2.1]
      exact (Y.sheet x _).mpr rfl
    ext g
    obtain ⟨fin,s,t,Ls,ht,inc,hs,eq⟩ := each g
    let := fin.fintype
    refine eq.trans (sumHits Y g inc ?_ _ ?_)
    · intro x
      exact ⟨fun hx => (uniq x).unique (hit x) hx, fun he => he ▸ hit x⟩
    · intro x
      obtain ⟨h1,h2⟩ := Y.oriented e ⟨x.val,inc x.property⟩ (s x) t (Ls x) ht
        (hs x).1 (hs x).2
      rw [h1,Units.val_one,one_mul]
      exact h2
  constructor
  · refine ⟨F.lo,F.hi,h,c ∘ F.lo,F.u,z ∘ F.lo,F.w,fun i => ⟨(hz _).1,F.hw i⟩,?_,F.pu,?_⟩
    · intro j x
      dsimp only [Function.comp_apply]
      rw [hc]
      exact congrFun (F.hl _).2 _
    · intro _ i
      have eq := (coords b F.lo (v i) (R i)).mpr (coeff i)
      simp_rw [act,hb] at eq
      exact eq
  · rintro A ⟨_,c',z',hc',hz',rows⟩
    have cz (j : Fin n) : c' j = c (F.lo j) := by
      apply P202Specs.RelativeSingularChains.PairMap.ext
      ext x
      exact Subtype.ext $ (hc' j x).trans (hc _ x).symm
    have zz (j : Fin n) : z' j = z (F.lo j) :=
      localInj k ((hz' j).2.trans (hz _).2.symm)
    apply Matrix.ext
    intro i j
    have row : v i = ∑ a, A i a • b (F.lo a) := by
      simp_rw [act,hb]
      have eq := rows i
      simp_rw [cz,zz] at eq
      exact eq
    exact (((coords b F.lo (v i) (A i)).mp row) j).symm.trans (coeff i j)

private theorem sumSwap {G X Y : Type} [Group G] [Fintype X] [Fintype Y]
    (e : X ≃ Y) (a : X → G) (b : Y → G) (u : X → ℤˣ) (v : Y → ℤˣ) (s : ℤˣ)
    (inv : ∀ x, b (e x) = (a x)⁻¹) (sign : ∀ x, v (e x) = s * u x) :
    (∑ y, MonoidAlgebra.single (b y) (v y).val) =
    s.val • bar (∑ x, MonoidAlgebra.single (a x) (u x).val) := by
  have rev := Bands.reversal.2.1 (fun (_ _ : Unit) => X) (fun _ _ => a)
    (fun _ _ => u) s () ()
  refine Eq.trans ?_ rev
  change _ = ∑ x : X, MonoidAlgebra.single (a x)⁻¹ (s * u x).val
  symm
  apply Fintype.sum_equiv e
  intro x
  rw [inv,sign]

theorem compare : MatrixDualSpec.statement := by
  intro d n L N C hd T U D _ _ p hp A matched
  obtain ⟨M,F,B,rows,⟨X⟩⟩ := matched
  have forward := (calculation (T := T) hp (by decide) F X.front).2 A rows
  have backward := (calculation (T := U) hp (by omega) B X.back).1
  obtain ⟨e,he⟩ := Bands.orientation M X.orient X.perm
  let s := X.coreSign * e
  refine ⟨s,_,?_,backward⟩
  intro i j
  have inverse (x : F.pts i j) :
      (X.back j i).label (X.swap i j x) = ((X.front i j).label x)⁻¹ := by
    symm
    apply ((X.back j i).sheet _ _).mp
    rw [X.atA,← X.liftA]
    apply (Bands.reversal.1 p _ _ _).mp
    have eq := ((X.front i j).sheet x _).mpr rfl
    rw [X.atB,← X.liftB] at eq
    exact eq
  have signs (x : F.pts i j) :
      (X.back j i).ε (X.swap i j x) = s * (X.front i j).ε x := by
    apply Units.ext
    apply Int.cast_injective (α := ℝ)
    rw [X.opposite,he]
    simp only [s,Units.val_mul,Int.cast_mul,X.positive,mul_assoc]
  let := (X.front i j).fin.fintype
  let := (X.back j i).fin.fintype
  rw [forward]
  exact sumSwap (X.swap i j) (X.front i j).label (X.back j i).label
    (X.front i j).ε (X.back j i).ε s inverse signs

end IndexGeometry.TOP08.MatrixDualIncidence
