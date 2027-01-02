import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFrameBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_7
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieFormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativeCore

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieFormal
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec MovieFormalSpec
open JointTopology.Homotopy
open RelativeCore hiding atCore
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

section
variable {X : TopCat.{0}} {B : PlaneBundle ℝ X} {Y : Type} [TopologicalSpace Y]
  {g : Y → X} {l j : ℕ}

def change (D : Triv B g j) (e : V l ≃ₗ[ℝ] V j) : Triv B g l where
  coord y := e.trans (D.coord y)
  cont := D.cont.comp (continuous_fst.prodMk
    (e.toContinuousLinearEquiv.continuous.comp continuous_snd))

abbrev Along (B : PlaneBundle ℝ X) (g : Y → X) (l : ℕ) :=
  Triv B (fun z : Time × Y => g z.2) l

def clip (s : ℝ) : Time := Set.projIcc 0 1 zero_le_one s

@[fun_prop] lemma clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)

lemma clip_zero : clip 0 = 0 := Set.projIcc_left _
lemma clip_one : clip 1 = 1 := Set.projIcc_right _

lemma glue (D E : Along B g l) (eq : ∀ y w, D.coord (1,y) w = E.coord (0,y) w) :
    ∃ F : Along B g l, (∀ y w, F.coord (0,y) w = D.coord (0,y) w) ∧
      ∀ y w, F.coord (1,y) w = E.coord (1,y) w := by
  let a (t : Time) := clip (2*t.val)
  let b (t : Time) := clip (2*t.val-1)
  let f (z : Time × Y) : V l ≃ₗ[ℝ] B.Fiber (g z.2) :=
    if 2*z.1.val ≤ 1 then D.coord (a z.1,z.2) else E.coord (b z.1,z.2)
  refine ⟨⟨f,?_⟩,?_,?_⟩
  · have hf (p : (Time × Y) × V l) : B.point (g p.1.2) (f p.1 p.2) =
        if 2*p.1.1.val ≤ 1 then B.point _ (D.coord (a p.1.1,p.1.2) p.2)
        else B.point _ (E.coord (b p.1.1,p.1.2) p.2) := by unfold f; split <;> rfl
    simp_rw [hf]
    refine continuous_if_le (by fun_prop) continuous_const
      (D.cont.comp (show Continuous (fun p : (Time × Y) × V l =>
        ((a p.1.1,p.1.2),p.2)) by unfold a; fun_prop)).continuousOn
      (E.cont.comp (show Continuous (fun p : (Time × Y) × V l =>
        ((b p.1.1,p.1.2),p.2)) by unfold b; fun_prop)).continuousOn ?_
    intro p hp
    have ha : a p.1.1 = 1 := by unfold a; rw [hp,clip_one]
    have hb : b p.1.1 = 0 := by unfold b; rw [hp,sub_self,clip_zero]
    exact congrArg (B.point (g p.1.2)) (show D.coord (a p.1.1,p.1.2) p.2 = E.coord (b p.1.1,p.1.2) p.2 by rw [ha,hb,eq])
  · intro y w
    change f (0,y) w = _
    have ha : a 0 = 0 := by change clip (2*0) = 0; rw [mul_zero,clip_zero]
    rw [show f (0,y) = D.coord (0,y) by unfold f; rw [ite_eq_left (by norm_num : 2 * ((0 : Time).val) ≤ 1),ha]]
  · intro y w
    change f (1,y) w = _
    have hb : b 1 = 1 := by change clip (2*1-1) = 1; norm_num; exact clip_one
    rw [show f (1,y) = E.coord (1,y) by unfold f; rw [ite_eq_right (by norm_num : ¬ 2 * ((1 : Time).val) ≤ 1),hb]]

variable [CompactSpace Y] [T2Space Y]

/-- Transport a path of comparisons at the start of a collar to its far end,
using the two given lifts on the sides of the square. -/
lemma propagate (H : C(Time × Y,X)) (D E : Triv B H l)
    (S : Along B (fun y => H (0,y)) l)
    (hD : ∀ y w, S.coord (0,y) w = D.coord (0,y) w)
    (hE : ∀ y w, S.coord (1,y) w = E.coord (0,y) w) :
    ∃ F : Along B (fun y => H (1,y)) l,
      (∀ y w, F.coord (0,y) w = D.coord (1,y) w) ∧
      ∀ y w, F.coord (1,y) w = E.coord (1,y) w := by
  let p : C(Y × Time,X) := ⟨fun z => H z.swap,H.continuous.comp continuous_swap⟩
  let W := B.pullback p
  let m := fun j => (Transport.moves W j).some
  let lift (r : Time → Time) (hr : Continuous r)
      (A : Triv B (fun z : Time × Y => H (r z.1,z.2)) l) :
      Along B (fun y => H (1,y)) l := {
    coord := fun z => (A.coord z).trans (Transport.travel W m z.2 (r z.1) 1)
    cont := by
      apply (Transport.pull_cont B p (fun z : (Time × Y) × V l => (z.1.2,1))
        (continuous_fst.snd.prodMk continuous_const) _).mp
      apply Transport.travel_cont W m (fun z : (Time × Y) × V l => z.1.2)
        (fun z => r z.1.1) (fun _ => 1) (fun z => A.coord z.1 z.2)
        continuous_fst.snd (hr.comp continuous_fst.fst) continuous_const
      exact (Transport.pull_cont B p (fun z : (Time × Y) × V l => (z.1.2,r z.1.1))
        (continuous_fst.snd.prodMk (hr.comp continuous_fst.fst)) _).mpr A.cont }
  let rev := unitInterval.symm
  let U := lift rev unitInterval.continuous_symm (reindex D (fun z : Time × Y => (rev z.1,z.2))
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
  let V' := lift (fun _ => 0) continuous_const S
  let Z := lift id continuous_id E
  have hu (y : Y) (w : V l) : U.coord (1,y) w = V'.coord (0,y) w := by
    change Transport.travel W m y (rev 1) 1 (D.coord (rev 1,y) w) =
      Transport.travel W m y 0 1 (S.coord (0,y) w)
    rw [hD,show rev 1 = 0 from unitInterval.symm_one]
  obtain ⟨R,r₀,r₁⟩ := glue U V' hu
  obtain ⟨F,f₀,f₁⟩ := glue R Z (fun y w => (r₁ y w).trans
    (congrArg (Transport.travel W m y 0 1) (hE y w)))
  refine ⟨F,fun y w => (f₀ y w).trans ((r₀ y w).trans ?_),fun y w =>
    (f₁ y w).trans (Transport.travel_same W m y 1 _)⟩
  change Transport.travel W m y (rev 0) 1 (D.coord (rev 0,y) w) = _
  rw [show rev 0 = 1 from unitInterval.symm_zero]
  exact Transport.travel_same W m y 1 _
end

section
variable {X : TopCat.{0}} {B : PlaneBundle ℝ X} {q l j : ℕ}

/-- The change of coordinates at the centre is constant in the sphere
variable. Its determinant may have either sign. -/
lemma diskChange (g : C(Disk q,X)) (D : Triv B g l) (E : Triv B g j) :
    ∃ (e : V l ≃ₗ[ℝ] V j) (F : Along B (fun y : Sphere q => g (rim y)) l),
      (∀ y w, F.coord (0,y) w = D.coord (rim y) w) ∧
      ∀ y w, F.coord (1,y) w = E.coord (rim y) (e w) := by
  let e := (D.coord (center q)).trans (E.coord (center q)).symm
  let p : C(Time × Sphere q,Disk q) :=
    (shrink q).comp ⟨fun z => (z.1,rim z.2),
      continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _)⟩
  have p₀ (y : Sphere q) : p (0,y) = center q := shrink_zero _
  have p₁ (y : Sphere q) : p (1,y) = rim y := shrink_one _
  let U := reindex D p p.continuous
  let Z := reindex (change E e) p p.continuous
  let S := reindex U (fun z : Time × Sphere q => (0,z.2))
    (continuous_const.prodMk continuous_snd)
  have eq (y : Sphere q) (w : V l) : S.coord (1,y) w = Z.coord (0,y) w := by
    change D.coord (p (0,y)) w = E.coord (p (0,y)) (e w)
    rw [p₀]
    exact (LinearEquiv.apply_symm_apply _ _).symm
  obtain ⟨F,h₀,h₁⟩ := propagate (g.comp p) U Z S (fun _ _ => rfl) eq
  obtain ⟨F',hf⟩ := replaceBase F (fun z => g (rim z.2)) (fun z => congrArg g (p₁ z.2))
  refine ⟨e,F',?_,?_⟩
  · intro y w
    apply point_inj B _
    rw [hf,h₀]
    change B.point _ (D.coord (p (1,y)) w) = _
    rw [p₁]
  · intro y w
    apply point_inj B _
    rw [hf,h₁]
    change B.point _ (E.coord (p (1,y)) (e w)) = _
    rw [p₁]
end

variable {k m : ℕ} {X : TopCat.{0}} {ξ : Oriented X}
  {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}

/-- Endpoint data induced by a trivialization over the movie. -/
def Matches (A : ListData P x d m) (i : Fin m) {l : ℕ}
    (f : S k → P.M) (D : Triv (target P) (fun y => P.f (f y)) l) : Prop :=
  (∀ y, f y = foot A i y) ∧
  ∃ (e : V l ≃ₗ[ℝ] V (A.l i)) (U : Along (target P) (fun y => P.f (f y)) l),
    (∀ y w, U.coord (0,y) w = D.coord y w) ∧
    ∀ y w, (target P).point _ (U.coord (1,y) w) =
      (target P).point _ ((A.ext i).last.coord (y,center _) (e w))

lemma matchEnd (A : ListData P x d m) (i : Fin m) {l : ℕ}
    (D : Triv (target P) (A.c i).g l)
    (U : Triv (target P) (fun z : Time × S k =>
      P.f ((A.ext i).H (z.1,z.2,center _))) l)
    (hu : ∀ y w, (target P).point _ (U.coord (0,y) w) =
      (target P).point _ (D.coord (rim y) w)) :
    Matches A i (fun y => (A.ext i).H (1,y,center _))
      (reindex U (fun y => (1,y)) (continuous_const.prodMk continuous_id)) := by
  let J : C(Time × S k,X) := P.f.comp ((A.ext i).H.comp
    ⟨fun z => (z.1,z.2,center _),continuous_fst.prodMk (continuous_snd.prodMk continuous_const)⟩)
  obtain ⟨e,F,h₀,h₁⟩ := diskChange (A.c i).g D (A.D i)
  obtain ⟨F',hf⟩ := replaceBase F (fun z => J (0,z.2)) (fun z =>
    ((A.c i).matchesRim z.2).trans (congrArg P.f ((A.ext i).start (z.2,center _)).symm))
  let Z := change (reindex (A.ext i).transport (fun z : Time × S k => (z.1,z.2,center _))
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))) e
  obtain ⟨R,r₀,r₁⟩ := propagate J U Z F'
    (fun y w => point_inj _ _ ((hf (0,y) w).trans (by rw [h₀]; exact (hu y w).symm)))
    (fun y w => point_inj _ _ ((hf (1,y) w).trans (by
      rw [h₁]; exact ((A.ext i).initial (y,center _) (e w)).symm)))
  exact ⟨fun y => (A.ext i).finish (y,center _),e,R,r₀,fun y w =>
    (congrArg ((target P).point _) (r₁ y w)).trans ((A.ext i).terminal (y,center _) (e w))⟩

lemma restrictEnd (A : ListData P x d m) (i : Fin m) {l : ℕ}
    (g : Disk (k+1) → X) (hg : ∀ z, g z = (A.c i).g z)
    (h : Time × S k → P.M) (hh : ∀ r y, h (r,y) = (A.ext i).H (r,y,center _))
    (f : S k → P.M) (hf : ∀ y, h (1,y) = f y)
    (D : Triv (target P) g l) (U : Triv (target P) (fun z => P.f (h z)) l)
    (Z : Triv (target P) (fun y => P.f (f y)) l)
    (hu : ∀ y w, (target P).point _ (U.coord (0,y) w) =
      (target P).point _ (D.coord (rim y) w))
    (hz : ∀ y w, (target P).point _ (Z.coord y w) =
      (target P).point _ (U.coord (1,y) w)) : Matches A i f Z := by
  obtain ⟨D',hd⟩ := replaceBase D (A.c i).g hg
  obtain ⟨U',ht⟩ := replaceBase U _ (fun z => congrArg P.f (hh z.1 z.2))
  obtain ⟨_,e,R,h₀,h₁⟩ := matchEnd A i D' U' (fun y w =>
    (ht (0,y) w).trans ((hu y w).trans (hd (rim y) w).symm))
  have he (y : S k) := (hh 1 y).symm.trans (hf y)
  obtain ⟨R',hr⟩ := replaceBase R (fun z => P.f (f z.2)) (fun z => congrArg P.f (he z.2))
  refine ⟨fun y => (he y).symm.trans ((A.ext i).finish (y,center _)),e,R',?_,
    fun y w => (hr (1,y) w).trans (h₁ y w)⟩
  intro y w
  apply point_inj (target P) _
  rw [hr,h₀]
  exact (ht (1,y) w).trans (hz y w).symm

def sliceFrame {l : ℕ} {f : Time × S k → P.M}
    (Z : Triv (target P) (fun z => P.f (f z)) l) (t : Time) :=
  reindex Z (fun y => (t,y)) (continuous_const.prodMk continuous_id)

lemma movieTriv (A B : ListData P x d m) (F : Family P.M k m)
    (hc : cores A B F) (i : Fin m) :
    let f := fun z : Time × S k => atCore (P := P) F z.1 (i,z.2)
    Continuous f ∧ ∃ Z : Triv (target P) (fun z => P.f (f z)) (A.l i),
      Matches A i (fun y => f (0,y)) (sliceFrame (P := P) (f := f) Z 0) ∧
      Matches B i (fun y => f (1,y)) (sliceFrame (P := P) (f := f) Z 1) := by
  intro f
  obtain ⟨G,H,hg,_,hh,he⟩ := hc i
  have hf (z : Time × S k) : H (z.1,1,z.2) = f z := (he z.1 z.2).2.1
  refine ⟨(H.continuous.comp (continuous_fst.prodMk
    (continuous_const.prodMk continuous_snd))).congr hf,?_⟩
  obtain ⟨D,_⟩ := extendFrame (A.D i) G (fun z => (hg z).1.symm)
  let J : C(Time × Time × S k,X) := P.f.comp (H.comp
    ⟨fun z => (z.2.1,z.1,z.2.2),continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)⟩)
  let W := reindex D (fun z : Time × S k => (z.1,rim z.2))
    (continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _))
  obtain ⟨U,hu⟩ := extendFrame W J (fun z => (he z.1 z.2).1)
  obtain ⟨Z,hz⟩ := replaceBase (reindex U (fun z => (1,z)) (continuous_const.prodMk continuous_id))
    (fun z => P.f (f z)) (fun z => congrArg P.f (hf z))
  have aux (C : ListData P x d m) (t : Time) (h₀ : ∀ z, G (t,z) = (C.c i).g z)
      (h₁ : ∀ r y, H (t,r,y) = (C.ext i).H (r,y,center _)) :
      Matches C i (fun y => f (t,y)) (sliceFrame (P := P) (f := f) Z t) :=
    restrictEnd C i (fun z => G (t,z)) h₀ (fun z => H (t,z)) h₁ _ (fun y => hf (t,y))
      (reindex D (fun z => (t,z)) (continuous_const.prodMk continuous_id))
      (reindex U (fun z : Time × S k => (z.1,t,z.2))
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))) _
      (fun y => hu (t,y)) (fun y => hz (t,y))
  exact ⟨Z,aux A 0 (fun z => (hg z).1) (fun r y => (hh r y).1),
    aux B 1 (fun z => (hg z).2) (fun r y => (hh r y).2)⟩

abbrev Stable (P : Representative (2*k+1) ξ) (l : ℕ) :=
  Comparison P (k+1) (k+1) l

def NullEnd (A : ListData P x d m) (i : Fin m) {l : ℕ}
    (K : S k → V l →L[ℝ] V P.b.ambient) : Prop :=
  ∃ (L : C(S k,Stable P l)) (c : Stable P l), (ContinuousMap.const _ c).Homotopic L ∧
    ∀ y u v w, (L y).val ((u,v),w) = (-inner ℝ y.val u,
      derivative P.M P.b.emb (foot A i y)
        (mfderiv 𝓘(ℝ,T k) P.M.model (A.t i).ext (pt y) (slice y u,v)) + K y w)

/-- Nullity survives a constant change of the normal coordinates, including
a reflection. No choice of a preferred component of GL is made here. -/
lemma nullEnd (A : ListData P x d m) (i : Fin m) {l : ℕ}
    (f : S k → P.M) (cf : Continuous f)
    (D : Triv (target P) (fun y => P.f (f y)) l) (hd : Matches A i f D)
    (K : S k → V l →L[ℝ] V P.b.ambient)
    (hk : ∀ y w, K y w = ((P.b.iso (f y)).symm (D.coord y w)).val) :
    NullEnd A i K := by
  obtain ⟨h,e,U,h₀,h₁⟩ := hd
  let Q := A.ext i
  let C := (LinearEquiv.refl ℝ (T k)).prodCongr e
  let L (z : Time × S k) := C.trans (Q.L z.1 (z.2,center _))
  let M (z : Time × S k) : Stable P l :=
    ⟨(L z).toLinearMap.toContinuousLinearMap,(L z).bijective⟩
  have cm : Continuous M := by
    apply Continuous.subtype_mk
    apply continuous_clm_apply.mpr
    intro w
    exact Q.continuous.comp ((continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)).prodMk (continuous_const (y := C w)))
  let y₀ : S k := ⟨EuclideanSpace.single 0 1, by simp⟩
  let L₁ : C(S k,Stable P l) := ⟨fun y => M (1,y),cm.comp (continuous_const.prodMk continuous_id)⟩
  have hl : (ContinuousMap.const _ (M (0,y₀))).Homotopic L₁ := by
    refine ⟨⟨⟨M,cm⟩,?_,fun _ => rfl⟩⟩
    intro y
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro w
    exact congrArg (fun a => a (C w)) (Q.constant (y,center _) (y₀,center _))
  obtain ⟨N',hn,_⟩ := normalFamily (R := P) (fun z : Time × S k => f z.2)
    (cf.comp continuous_snd) U
  let R (z : Time × S k) := (LinearEquiv.refl ℝ (T k)).prodCongr
    ((U.coord z).trans (U.coord (1,z.2)).symm)
  let J (z : Time × S k) := (L₁ z.2).val.comp (R z).toLinearMap.toContinuousLinearMap
  have hj (z : Time × S k) (u v : N k) (w : V l) :
      J z ((u,v),w) = (-inner ℝ z.2.val u,
        derivative P.M P.b.emb (foot A i z.2)
          (mfderiv 𝓘(ℝ,T k) P.M.model (A.t i).ext (pt z.2) (slice z.2 u,v)) + N' z w) := by
    let w' := (U.coord (1,z.2)).symm (U.coord z w)
    change Q.L 1 (z.2,center _) ((u,v),e w') = _
    rw [Q.boundary,hn]
    have eq := normal_eq (R := P) (h z.2) (h₁ z.2 w')
    unfold w' at eq
    rw [LinearEquiv.apply_symm_apply] at eq
    exact Prod.ext rfl (congrArg (_ + ·) eq.symm)
  have cj : Continuous J := by
    apply continuous_clm_apply.mpr
    rintro ⟨⟨u,v⟩,w⟩
    simp_rw [hj]
    exact (continuous_snd.subtype_val.inner continuous_const).neg.prodMk
      (((tangentColumns (R := P) (A.t i) u v).comp
        (continuous_snd.prodMk (continuous_const (y := center (k+1))))).add (N'.continuous.clm_apply (continuous_const (y := w))))
  let F : C(Time × S k,Stable P l) :=
    ⟨fun z => ⟨J z,(L₁ z.2).property.comp (R z).bijective⟩,cj.subtype_mk _⟩
  let L₀ : C(S k,Stable P l) :=
    ⟨fun y => F (0,y),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hJ : L₀.Homotopic L₁ := by
    refine ⟨⟨F,fun _ => rfl,?_⟩⟩
    intro y
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    rintro ⟨a,w⟩
    change (L₁ y).val (a,(U.coord (1,y)).symm (U.coord (1,y) w)) = (L₁ y).val (a,w)
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨L₀,_,hl.trans hJ.symm,?_⟩
  intro y u v w
  change J (0,y) ((u,v),w) = _
  rw [hj,hn,h₀,hk]

section Descent
open P202.Cellular P202.Topology P202.Topology.CellularApproximation.Cylinder
open JointTopology HCG HReplacements JointGeometry.Spectra.Specs
open HSphereConn.Spec JointTopology.Bundles.Stages
open private reflect cylinderBound from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ConnectedLift
open private move from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange
set_option backward.isDefEq.respectTransparency false

def ends (k : ℕ) : Set (Time × S k) := {z | z.1 = 0 ∨ z.1 = 1}

lemma cylinderCells (hk : 2 ≤ k) :
    ∃ (_ : CWStructure (Time × S k)) (A : Subcomplex (Time × S k)),
      A.carrier = ends k ∧ ∀ n, Nonempty (Cell (Time × S k) n) → n ≤ k+1 := by
  cases k with
  | zero => omega
  | succ r =>
    obtain ⟨c,_,sp⟩ := C4_7.sphereCells (r := r) (Homeomorph.refl (S (r+1)))
    let := c
    have dim (n : ℕ) (hn : Nonempty (Cell (S (r+1)) n)) : n ≤ r+1 := by
      by_contra h
      exact (sp.1 n (by omega) (by omega)).false hn.some
    let := cylinderCWStructure (S (r+1))
    obtain ⟨A,ha⟩ := cylinderCW_relativeSubcomplex _ (emptySubcomplex (S (r+1)))
    refine ⟨_,A,?_,cylinderBound (Nat.lt_succ_self _) dim⟩
    rw [ha]
    ext z
    change (z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ (emptySubcomplex _).carrier) ↔ _
    simp [ends]

lemma relativeMaps {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactlyGeneratedSpace Y] {d : ℕ} (hy : ConnectedBelow d Y)
    (hk : 2 ≤ k) (hd : k+1 < d) (a b : C(Time × S k,Y))
    (hab : Set.EqOn a b (ends k)) : a.HomotopicRel b (ends k) := by
  obtain ⟨cw,A,ha,dim⟩ := cylinderCells hk
  let := cw
  let p : Spaces.Maps (based Y hy.1.some) (based Unit ()) :=
    ⟨ContinuousMap.const _ (),rfl⟩
  have hp : Spaces.connectedMap d p := by
    intro u
    let F := {z : Y × C(Time,Unit) // z.2 0 = () ∧ z.2 1 = u}
    let e : K F ≃ₜ Y := {
      toFun z := (forgetK z).val.1
      invFun y := forgetK.symm ⟨(y,ContinuousMap.const _ ()),rfl,Subsingleton.elim _ _⟩
      left_inv z := forgetK.injective (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)))
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_forgetK).fst
      continuous_invFun := HCGMaps.liftContinuous ((continuous_id.prodMk continuous_const).subtype_mk _) }
    have hf := JointTopology.Bundles.Stages.transfer e hy
    refine ⟨fun _ => hf.1,fun _ => hf.2.1 (by omega),?_⟩
    rintro (_|n) hn h z
    · omega
    exact ⟨fun i j => MulOpposite.op_injective ((hf.2.2 n (by omega) z).elim _ _)⟩
  rw [← ha] at hab ⊢
  have hv : IsCGWH (based Y hy.1.some) := by
    change UCompactlyGeneratedSpace.{0} Y ∧ WeakHausdorff Y
    exact ⟨inferInstance,weakHausdorff_of_t2⟩
  have hw : IsCGWH (based Unit ()) := by
    change UCompactlyGeneratedSpace.{0} Unit ∧ WeakHausdorff Unit
    exact ⟨inferInstance,weakHausdorff_of_t2⟩
  exact reflect p hv hw
    A (.inr ⟨d,hp,k+1,hd,dim⟩) hab (ContinuousMap.HomotopicRel.refl _)

open RelativeCore.Completion Submodule InnerProductSpace
variable {U G : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Match the spans of two partial frames by an ambient automorphism
which is the identity at both ends. -/
lemma alignRanges (hk : 2 ≤ k) (hd : k+1 < Module.finrank ℝ G - Module.finrank ℝ U)
    (a b : C(Time × S k,U →L[ℝ] G))
    (ha : ∀ z, Function.Injective (a z)) (hb : ∀ z, Function.Injective (b z))
    (he : Set.EqOn a b (ends k)) :
    ∃ L : C(Time × S k,G →L[ℝ] G), (∀ z, Function.Bijective (L z)) ∧
      (∀ z ∈ ends k, ∀ w, L z w = w) ∧
      ∀ z, LinearMap.range ((L z).comp (a z)).toLinearMap = LinearMap.range (b z).toLinearMap := by
  let n := Module.finrank ℝ G
  let r := Module.finrank ℝ U
  let J : G ≃L[ℝ] Columns.E n := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let p := Module.finBasis ℝ U
  let frame (A : U →L[ℝ] G) (h : Function.Injective A) : Mono n r :=
    ⟨fun i => J (A (p i)),p.linearIndependent.map'
      (J.toLinearEquiv.toLinearMap.comp A.toLinearMap)
      (LinearMap.ker_eq_bot.mpr (J.injective.comp h))⟩
  let normed (A : C(Time × S k,U →L[ℝ] G)) (h : ∀ z, Function.Injective (A z)) :
      C(Time × S k,JointTopology.Bundles.Stages.V ℝ n r) :=
    ⟨fun z => normalize (frame (A z) (h z)),normalize_cont.comp
      ((continuous_pi fun i => J.continuous.comp
      (A.continuous.clm_apply (continuous_const (y := p i)))).subtype_mk _)⟩
  have hn : k+1 < n-r := hd
  have eq : Set.EqOn (normed a ha) (normed b hb) (ends k) := by
    intro z hz
    apply congrArg normalize
    exact Subtype.ext (funext fun i => congrArg (fun f : U →L[ℝ] G => J (f (p i))) (he hz))
  obtain ⟨T',_,fix,act⟩ := move (relativeMaps (Columns.prove_stiefel n r (by omega))
    hk hn _ _ eq)
  let R (z : Time × S k) := Columns.iso (T' (1,z))
  let L (z : Time × S k) := (J.trans (R z).toContinuousLinearEquiv).trans J.symm
  have ct : Continuous (Columns.op ∘ T') := continuous_induced_rng.mp T'.continuous
  have cl : Continuous fun z => (L z).toContinuousLinearMap := by
    apply continuous_clm_apply.mpr
    intro w
    exact J.symm.continuous.comp ((ct.comp (continuous_const.prodMk continuous_id)).clm_apply
      (continuous_const (y := J w)))
  refine ⟨⟨_,cl⟩,fun z => (L z).bijective,fun z hz w =>
    (congrArg J.symm (fix 1 z hz (J w))).trans (J.symm_apply_apply w),?_⟩
  intro z
  have spanEq (A : U →L[ℝ] G) (h : Function.Injective A) :
      span ℝ (Set.range (normalize (frame A h)).val) =
        map J.toLinearEquiv.toLinearMap (LinearMap.range A.toLinearMap) := by
    rw [show span ℝ (Set.range (normalize (frame A h)).val) =
      span ℝ (Set.range (frame A h).val) from
      (span_gramSchmidtNormed_range (𝕜 := ℝ) (frame A h).val).trans (span_gramSchmidt ℝ _)]
    change span ℝ (Set.range (J.toLinearEquiv.toLinearMap ∘ A.toLinearMap ∘ p)) = _
    rw [Set.range_comp,← Submodule.map_span,Set.range_comp,← Submodule.map_span,
      p.span_eq,Submodule.map_top]
  have hmap : map (R z).toLinearEquiv.toLinearMap
      (map J.toLinearEquiv.toLinearMap (LinearMap.range (a z).toLinearMap)) =
      map J.toLinearEquiv.toLinearMap (LinearMap.range (b z).toLinearMap) := by
    rw [← spanEq _ (ha z),← spanEq _ (hb z),Submodule.map_span,← Set.range_comp,
      show (R z).toLinearEquiv.toLinearMap ∘ (normalize (frame (a z) (ha z))).val =
        (normalize (frame (b z) (hb z))).val from funext (act z)]
  apply Submodule.map_injective_of_injective J.toLinearEquiv.injective
  rw [← hmap]
  ext w
  simp only [Submodule.mem_map,LinearMap.mem_range]
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨v,rfl⟩,rfl⟩,(J.apply_symm_apply (R z (J (a z v)))).symm⟩
  · rintro ⟨_,⟨_,⟨v,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨v,rfl⟩,J.apply_symm_apply (R z (J (a z v)))⟩
end Descent

section Projection
lemma tangentProjector (P : Representative (2*k+1) ξ) :
    ∃ Q : C(P.M,V P.b.ambient →L[ℝ] V P.b.ambient),
      ∀ y, (∀ v, Q y v ∈ LinearMap.range (derivative P.M P.b.emb y)) ∧
      (∀ v ∈ LinearMap.range (derivative P.M P.b.emb y), Q y v = v) ∧
      ∀ v, Q y v = 0 ↔ v ∈ normal P.M P.b.emb y := by
  let := P.compact
  let D := fun y => LinearMap.range (derivative P.M P.b.emb y)
  have sub := (((NormalBundles.ambient P.M).2 _ _ P.b.regular).1).1
  have hex (x : P.M) : ∃ B, Complement.OrthogonalOnto B (D x) := by
    obtain ⟨U,_,hx,B,hB⟩ := Complement.localProjection D sub x
    exact ⟨_,hB ⟨x,hx⟩⟩
  choose Q hq using hex
  have cq : Continuous Q := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨U,ho,hx,B,hB⟩ := Complement.localProjection D sub x
    apply ContinuousOn.continuousAt _ (ho.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    exact B.continuous.congr fun y => Complement.unique (hB y) (hq y.val)
  refine ⟨⟨fun y => (Q y).mulVecLin.toContinuousLinearMap,
    continuous_clm_apply.mpr (fun v => cq.matrix_mulVec continuous_const)⟩,?_⟩
  intro y
  change (∀ v, (Q y).mulVecLin v ∈ D y) ∧
    (∀ v ∈ D y, (Q y).mulVecLin v = v) ∧ _
  rw [← (hq y).2.1]
  refine ⟨fun v => ⟨v,rfl⟩,?_,(hq y).2.2⟩
  rintro _ ⟨v,rfl⟩
  exact (hq y).1 _
end Projection

section Orientation

abbrev NormalCoord (P : Representative (2*k+1) ξ) (l : ℕ) (y : P.M) :=
  V l ≃ₗ[ℝ] normal P.M P.b.emb y

def nBasis {l : ℕ} {y : P.M} (e : NormalCoord P l y) :=
  (Pi.basisFun ℝ (Fin l)).map e

lemma ambientDim {l : ℕ} {y : P.M} (e : NormalCoord P l y) :
    P.b.ambient = P.M.dim + l := by
  let := P.compact
  obtain ⟨J,_⟩ := ((NormalBundles.ambient P.M).2 _ _ P.b.regular).2 y
  have eq := (((LinearEquiv.refl ℝ (Tangent P.M y)).prodCongr e).trans J).finrank_eq
  change Module.finrank ℝ (V P.M.dim × V l) = Module.finrank ℝ (V P.b.ambient) at eq
  simpa [V,Module.finrank_prod] using eq.symm

lemma orientationAlong {l : ℕ} {u v : P.M} (p : Time → P.M) (cp : Continuous p)
    (hu : p 0 = u) (hv : p 1 = v) (K : ∀ t, NormalCoord P l (p t))
    (ck : ∀ w, Continuous fun t => (K t w).val)
    (a : Frame P.M u) (b : Frame P.M v) (hab : P.o.sign u a = P.o.sign v b) :
    ∃ (e : NormalCoord P l u) (g : NormalCoord P l v),
      (∀ w, (e w).val = (K 0 w).val) ∧ (∀ w, (g w).val = (K 1 w).val) ∧
      polarity (ordered (ambientDim e) (derivative P.M P.b.emb u) a (nBasis e)).det =
        polarity (ordered (ambientDim g) (derivative P.M P.b.emb v) b (nBasis g)).det := by
  subst u v
  let := P.compact
  obtain ⟨s,unit,ord,_,cont⟩ :=
    (NormalBundles.induced P.M P.o _ _ P.b.regular).1 l (ambientDim (K 0))
  let f (t : Time) := s (p t) (nBasis (K t))
  have cf : Continuous f := cont Time p cp (fun t => nBasis (K t))
    (fun i => ck ((Pi.basisFun ℝ (Fin l)) i))
  have ne (t : Time) : f t ≠ 0 := by
    intro h
    have hz : |f t| = 1 := unit _ _
    rw [h,abs_zero] at hz
    exact zero_ne_one hz
  have eq : f 0 = f 1 := by
    have h₀ : |f 0| = 1 := unit _ _
    have h₁ : |f 1| = 1 := unit _ _
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h₀ with h|h <;>
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h₁ with j|j
    · exact h.trans j.symm
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (show (0:Time) ≤ 1 from bot_le)
        cf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) by simp [j,h])
      exact (ne t ht).elim
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:Time) ≤ 1 from bot_le)
        cf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) by simp [j,h])
      exact (ne t ht).elim
    · exact h.trans j.symm
  refine ⟨K 0,K 1,fun _ => rfl,fun _ => rfl,?_⟩
  exact (ord _ a _).symm.trans ((congrArg₂ (· * ·) hab eq).trans (ord _ b _))

lemma spatialPath {n : ℕ} [Nontrivial (Fin n)] (A B : Square n)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (he : polarity A.det = polarity B.det) :
    ∃ R : C(Time,V n →L[ℝ] V n), (∀ t, Function.Bijective (R t)) ∧
      (∀ w, R 0 w = w) ∧ ∀ i, R 1 (fun j => A j i) = fun j => B j i := by
  have h : Real.sign A.det = Real.sign B.det := by
    unfold polarity at he
    rcases ha.lt_or_gt with h|h <;> rcases hb.lt_or_gt with j|j <;>
      simp [Real.sign_of_neg,Real.sign_of_pos,h,j,h.not_gt,j.not_gt] at he ⊢ <;> exact he
  obtain ⟨Q,cq,hq,q₀,q₁⟩ := JointTopology.DFrameBoundary.connect A B ha h
  have bij (M : Square n) (hm : M.det ≠ 0) : Function.Bijective M.mulVecLin := by
    have inj : Function.Injective M.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hm
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  let L := LinearEquiv.ofBijective A.mulVecLin (bij _ ha)
  let R (t : Time) := ((Q t.val).mulVecLin.comp L.symm.toLinearMap).toContinuousLinearMap
  have c : Continuous Q := continuous_matrix fun i j => (cq i j).continuous
  refine ⟨⟨R,continuous_clm_apply.mpr (fun w =>
    (c.comp continuous_subtype_val).matrix_mulVec (continuous_const (y := L.symm w)))⟩,
    fun t => (bij _ (hq _)).comp L.symm.bijective,?_,?_⟩
  · intro w
    change (Q 0).mulVecLin (L.symm w) = w
    rw [show Q 0 = A from q₀.eq_of_nhds]
    exact L.apply_symm_apply _
  · intro i
    have hc (M : Square n) : M.mulVecLin (Pi.single i 1) = fun j => M j i :=
      Matrix.mulVec_single_one M i
    change (Q 1).mulVecLin (L.symm _) = _
    rw [show Q 1 = B from q₁.eq_of_nhds,← hc A,← hc B]
    exact congrArg B.mulVecLin (L.symm_apply_apply _)

def tubeD (A : ListData P x d m) (i : Fin m) (y : S k) :
    T k →ₗ[ℝ] Tangent P.M (foot A i y) :=
  (mfderiv 𝓘(ℝ,T k) P.M.model (A.t i).ext (pt y)).toLinearMap

lemma tangentChange (A B : ListData P x d m) (ho : sameOrientation A B)
    (i : Fin m) (y : S k) :
    ∃ (E : Tangent P.M (foot A i y) ≃ₗ[ℝ] Tangent P.M (foot B i y))
      (a : Frame P.M (foot A i y)),
      P.o.sign _ a = P.o.sign _ (a.map E) ∧
      ∀ w : T k, inner ℝ y.val w.1 = 0 → E (tubeD A i y w) = tubeD B i y w := by
  let r : T k ≃ₗ[ℝ] ℝ × Tangent P.M (foot A i y) :=
    LinearEquiv.ofBijective _ (radialBijective (A.t i) (y,center _) (by rw [P.dim]; omega))
  let s : Tangent P.M (foot A i y) →ₗ[ℝ] T k :=
    r.symm.toLinearMap.comp (LinearMap.inr ℝ _ _)
  have hr (w : T k) (hw : inner ℝ y.val w.1 = 0) : r w = (0,tubeD A i y w) := by
    change (-inner ℝ y.val w.1,tubeD A i y (w.1 - inner ℝ y.val w.1 • y.val,w.2)) = _
    rw [hw,zero_smul,sub_zero,neg_zero]
  have hs (u) : inner ℝ y.val (s u).1 = 0 := by
    have eq : r (s u) = (0,u) := r.apply_symm_apply _
    exact neg_eq_zero.mp (congrArg Prod.fst eq)
  have hsa (u) : tubeD A i y (s u) = u := by
    have eq : r (s u) = (0,u) := r.apply_symm_apply _
    exact congrArg Prod.snd ((hr _ (hs u)).symm.trans eq)
  have inj : Function.Injective ((tubeD B i y).comp s) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    have eq := (B.t i).immersion (y,center _) _ _ (hs u) h
    rw [← hsa u,show s u = 0 from Prod.ext eq.1 eq.2,map_zero]
  let E := LinearEquiv.ofBijective _ ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  let a : Frame P.M (foot A i y) := Pi.basisFun ℝ _
  refine ⟨E,a,ho i y (fun j => s (a j)) (fun j => hs _) a (a.map E)
    (fun j => (hsa _).symm) (fun j => rfl),?_⟩
  intro w hw
  change tubeD B i y (r.symm (0,tubeD A i y w)) = _
  rw [← hr w hw,LinearEquiv.symm_apply_apply]

lemma orientPath (hk : 2 ≤ k) (A B : ListData P x d m) (ho : sameOrientation A B)
    (i : Fin m) (y : S k) {l : ℕ}
    (p : Time → P.M) (cp : Continuous p) (h₀ : p 0 = foot A i y) (h₁ : p 1 = foot B i y)
    (K : ∀ t, NormalCoord P l (p t)) (ck : ∀ w, Continuous fun t => (K t w).val) :
    ∃ R : C(Time,V P.b.ambient →L[ℝ] V P.b.ambient), (∀ t, Function.Bijective (R t)) ∧
      (∀ v, R 0 v = v) ∧
      (∀ w : T k, inner ℝ y.val w.1 = 0 →
        R 1 (derivative P.M P.b.emb (foot A i y) (tubeD A i y w)) =
          derivative P.M P.b.emb (foot B i y) (tubeD B i y w)) ∧
      ∀ w, R 1 (K 0 w).val = (K 1 w).val := by
  obtain ⟨E,a,he,ht⟩ := tangentChange A B ho i y
  obtain ⟨e,g,he₀,hg₁,sign⟩ := orientationAlong p cp h₀ h₁ K ck a (a.map E) he
  let := P.compact
  have hn (u : P.M) (b : Frame P.M u) (c : NormalCoord P l u) :
      (ordered (ambientDim c) (derivative P.M P.b.emb u) b (nBasis c)).det ≠ 0 := by
    obtain ⟨J,hJ⟩ := ((NormalBundles.ambient P.M).2 _ _ P.b.regular).2 u
    exact NormalBundles.ord_nz _ _ _ hJ _ _
  have dim := ambientDim e
  have : Nontrivial (Fin P.b.ambient) := Fin.nontrivial_iff_two_le.mpr (by
    rw [dim,P.dim]; omega)
  obtain ⟨R,bij,zero,last⟩ := spatialPath _ _ (hn _ a e) (hn _ (a.map E) g) sign
  let DA := derivative P.M P.b.emb (foot A i y)
  let DB := derivative P.M P.b.emb (foot B i y)
  refine ⟨R,bij,zero,?_,?_⟩
  · have eq : (R 1).toLinearMap.comp DA = DB.comp E.toLinearMap := by
      apply a.ext
      intro j
      have h := last (Fin.cast dim.symm (Fin.castAdd l j))
      simp only [ordered,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_left] at h
      exact h
    intro w hw
    exact (DFunLike.congr_fun eq (tubeD A i y w)).trans (congrArg DB (ht w hw))
  · let C := (normal P.M P.b.emb (foot A i y)).subtype.comp e.toLinearMap
    let D := (normal P.M P.b.emb (foot B i y)).subtype.comp g.toLinearMap
    have eq : (R 1).toLinearMap.comp C = D := by
      apply (Pi.basisFun ℝ (Fin l)).ext
      intro j
      have h := last (Fin.cast dim.symm (Fin.natAdd P.M.dim j))
      simp only [ordered,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right] at h
      exact h
    intro w
    rw [← he₀,← hg₁]
    exact DFunLike.congr_fun eq w
end Orientation

section Assembly
variable {l : ℕ}

def BoundaryValue (A : ListData P x d m) (i : Fin m) (y : S k)
    (K : V l →L[ℝ] V P.b.ambient) (L : Stable P l) : Prop :=
  ∀ u v w, L.val ((u,v),w) = (-inner ℝ y.val u,
    derivative P.M P.b.emb (foot A i y) (tubeD A i y (slice y u,v)) + K w)

lemma stableMovie (hk : 2 ≤ k) (A B : ListData P x d m) (ho : sameOrientation A B)
    (i : Fin m) (f : Time × S k → P.M) (cf : Continuous f)
    (fa : ∀ y, f (0,y) = foot A i y) (fb : ∀ y, f (1,y) = foot B i y)
    (K : C(Time × S k,V l →L[ℝ] V P.b.ambient))
    (D : ∀ z, NormalCoord P l (f z)) (hd : ∀ z w, K z w = (D z w).val)
    (ha : NullEnd A i (fun y => K (0,y))) (hb : NullEnd B i (fun y => K (1,y))) :
    ∃ L : C(Time × S k,Stable P l),
      (∀ y, BoundaryValue A i y (K (0,y)) (L (0,y))) ∧
      ∀ y, BoundaryValue B i y (K (1,y)) (L (1,y)) := by
  obtain ⟨U,c,⟨H⟩,hu⟩ := ha
  obtain ⟨W,d',⟨G⟩,hw⟩ := hb
  let y : S k := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨R,bij,h₀,h₁,h₂⟩ := orientPath hk A B ho i y (fun t => f (t,y))
    (cf.comp (continuous_id.prodMk continuous_const)) (fa y) (fb y) (fun t => D (t,y))
    (fun w => ((K.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
      (continuous_const (y := w))).congr (fun t => hd (t,y) w))
  let J (t : Time) := ((ContinuousLinearMap.id ℝ ℝ).prodMap (R t)).comp (U y).val
  have cj : Continuous J := by
    apply continuous_clm_apply.mpr
    intro w
    exact continuous_const.prodMk (R.continuous.clm_apply (continuous_const (y := ((U y).val w).2)))
  let L (t : Time) : Stable P l :=
    ⟨J t,(Function.Bijective.prodMap Function.bijective_id (bij t)).comp (U y).property⟩
  have cl : Continuous L := cj.subtype_mk _
  have hL : (ContinuousMap.const (S k) (U y)).Homotopy (ContinuousMap.const _ (W y)) := by
    refine ⟨⟨fun z => L z.1,cl.comp continuous_fst⟩,?_,?_⟩
    · intro x
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro w
      exact Prod.ext rfl (h₀ _)
    · intro x
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      rintro ⟨⟨u,v⟩,w⟩
      change (((U y).val ((u,v),w)).1,R 1 ((U y).val ((u,v),w)).2) = (W y).val ((u,v),w)
      rw [hu,hw]
      exact Prod.ext rfl ((map_add (R 1) _ _).trans
        (congrArg₂ (· + ·) (h₁ (slice y u,v) (slice_orth y u)) (by rw [hd,hd,h₂])))
  let a : U.Homotopy (ContinuousMap.const _ (U y)) :=
    H.symm.trans (H.compContinuousMap (ContinuousMap.const _ y))
  let b : W.Homotopy (ContinuousMap.const _ (W y)) :=
    G.symm.trans (G.compContinuousMap (ContinuousMap.const _ y))
  let F := (a.trans hL).trans b.symm
  refine ⟨F.toContinuousMap,?_,?_⟩
  · intro z
    change BoundaryValue A i z _ (F (0,z))
    rw [F.apply_zero]
    exact hu z
  · intro z
    change BoundaryValue B i z _ (F (1,z))
    rw [F.apply_one]
    exact hw z

def sourceExtra (y : S k) : (ℝ × V l) →L[ℝ] (T k × V l) :=
  (((ContinuousLinearMap.fst ℝ ℝ (V l)).smulRight y.val).prod 0).prod
    (ContinuousLinearMap.snd ℝ ℝ (V l))

def targetExtra {n : ℕ} (K : V l →L[ℝ] V n) : (ℝ × V l) →L[ℝ] (ℝ × V n) :=
  (-(ContinuousLinearMap.id ℝ ℝ)).prodMap K

lemma unitInner (y : S k) : inner ℝ y.val y.val = 1 := by
  rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp y.property,one_pow]

lemma extraEq {A : ListData P x d m} {i : Fin m} {y : S k}
    {K : V l →L[ℝ] V P.b.ambient} {L : Stable P l}
    (h : BoundaryValue A i y K L) :
    L.val.comp (sourceExtra y) = targetExtra K := by
  apply ContinuousLinearMap.ext
  rintro ⟨r,w⟩
  change L.val ((r • y.val,0),w) = (-r,K w)
  rw [h,slice,inner_smul_right,unitInner,mul_one,sub_self,
    show ((0,0) : T k) = 0 from rfl,map_zero,map_zero,zero_add]


lemma straighten (hk : 2 ≤ k) (A B : ListData P x d m) (i : Fin m)
    (f : Time × S k → P.M)
    (K : C(Time × S k,V l →L[ℝ] V P.b.ambient))
    (D : ∀ z, NormalCoord P l (f z)) (hd : ∀ z w, K z w = (D z w).val)
    (L : C(Time × S k,Stable P l))
    (ha : ∀ y, BoundaryValue A i y (K (0,y)) (L (0,y)))
    (hb : ∀ y, BoundaryValue B i y (K (1,y)) (L (1,y))) :
    ∃ M : C(Time × S k,Stable P l), (∀ z ∈ ends k, M z = L z) ∧
      ∀ z, LinearMap.range ((M z).val.comp (sourceExtra z.2)).toLinearMap =
        LinearMap.range (targetExtra (K z)).toLinearMap := by
  let a : C(Time × S k,(ℝ × V l) →L[ℝ] (ℝ × V P.b.ambient)) :=
    ⟨fun z => (L z).val.comp (sourceExtra z.2),by
      apply continuous_clm_apply.mpr
      rintro ⟨r,w⟩
      exact L.continuous.subtype_val.clm_apply
        (((continuous_const.smul continuous_snd.subtype_val).prodMk continuous_const).prodMk
          (continuous_const (y := w)))⟩
  let b : C(Time × S k,(ℝ × V l) →L[ℝ] (ℝ × V P.b.ambient)) :=
    ⟨fun z => targetExtra (K z),by
      apply continuous_clm_apply.mpr
      rintro ⟨r,w⟩
      exact (continuous_const (y := -r)).prodMk (K.continuous.clm_apply (continuous_const (y := w)))⟩
  have ia (z) : Function.Injective (a z) := by
    apply (L z).property.1.comp
    apply (injective_iff_map_eq_zero (sourceExtra z.2 (l := l))).mpr
    rintro ⟨r,w⟩ h
    have hz : r • z.2.val = 0 := congrArg Prod.fst (congrArg Prod.fst h)
    have ht := congrArg (inner ℝ z.2.val) hz
    rw [inner_smul_right,unitInner,mul_one,inner_zero_right] at ht
    have hw : w = 0 := congrArg Prod.snd h
    exact Prod.ext ht hw
  have ib (z) : Function.Injective (b z) := by
    rintro ⟨r,w⟩ ⟨s,v⟩ h
    have eq : K z w = K z v := congrArg Prod.snd h
    rw [hd,hd] at eq
    exact Prod.ext (neg_injective (congrArg Prod.fst h)) ((D z).injective (Subtype.ext eq))
  have ab : Set.EqOn a b (ends k) := by
    rintro ⟨t,y⟩ (h|h)
    · change t = 0 at h
      subst t
      exact extraEq (ha y)
    · change t = 1 at h
      subst t
      exact extraEq (hb y)
  have dim : k+1 < Module.finrank ℝ (ℝ × V P.b.ambient) - Module.finrank ℝ (ℝ × V l) := by
    have eq := ambientDim (D (0,⟨EuclideanSpace.single 0 1,by simp⟩))
    rw [P.dim] at eq
    simp [Module.finrank_prod,V]
    omega
  obtain ⟨R,bij,fix,act⟩ := alignRanges hk dim a b ia ib ab
  refine ⟨⟨fun z => ⟨(R z).comp (L z).val,(bij z).comp (L z).property⟩,
    (R.continuous.clm_comp L.continuous.subtype_val).subtype_mk _⟩,?_,act⟩
  intro z hz
  exact Subtype.ext (ContinuousLinearMap.ext fun w => fix z hz _)

def project {n : ℕ} (Q : V n →L[ℝ] V n)
    (M : (T k × V l) →L[ℝ] (ℝ × V n)) : T k →L[ℝ] V n :=
  Q.comp ((ContinuousLinearMap.snd ℝ ℝ (V n)).comp
    (M.comp (ContinuousLinearMap.inl ℝ (T k) (V l))))

def FullAt (P : Representative (2*k+1) ξ) (x : P.M) (y : S k)
    (W : T k →L[ℝ] V P.b.ambient) : Prop :=
  W (y.val,0) = 0 ∧
    (∀ u v : N k, inner ℝ y.val u = 0 → W (u,v) = 0 → u = 0 ∧ v = 0) ∧
    LinearMap.range W.toLinearMap = LinearMap.range (derivative P.M P.b.emb x)

lemma projectFull (x : P.M) (y : S k) (Q : V P.b.ambient →L[ℝ] V P.b.ambient)
    (inT : ∀ v, Q v ∈ LinearMap.range (derivative P.M P.b.emb x))
    (onT : ∀ v ∈ LinearMap.range (derivative P.M P.b.emb x), Q v = v)
    (ker : ∀ v, Q v = 0 ↔ v ∈ normal P.M P.b.emb x)
    (K : V l →L[ℝ] V P.b.ambient) (D : NormalCoord P l x)
    (hd : ∀ w, K w = (D w).val)
    (M : Stable P l) (hm : LinearMap.range (M.val.comp (sourceExtra y)).toLinearMap =
        LinearMap.range (targetExtra K).toLinearMap) :
    FullAt P x y (project Q M.val) := by
  let R := Q.comp ((ContinuousLinearMap.snd ℝ ℝ (V P.b.ambient)).comp M.val)
  have hz (p : T k × V l) : R p = 0 ↔ ∃ (r : ℝ) (w : V l), ((r • y.val,0),w) = p := by
    constructor
    · intro h
      obtain ⟨w,hw⟩ := D.surjective ⟨_,(ker _).mp h⟩
      have ht : M.val p ∈ LinearMap.range (targetExtra K).toLinearMap := by
        refine ⟨(-(M.val p).1,w),Prod.ext (neg_neg _) ?_⟩
        exact (hd w).trans (congrArg Subtype.val hw)
      rw [← hm] at ht
      obtain ⟨⟨r,v⟩,hv⟩ := ht
      exact ⟨r,v,M.property.1 hv⟩
    · rintro ⟨r,w,rfl⟩
      have ht : M.val ((r • y.val,0),w) ∈ LinearMap.range (targetExtra K).toLinearMap :=
        hm ▸ (show M.val ((r • y.val,0),w) ∈ LinearMap.range
          (M.val.comp (sourceExtra y)).toLinearMap from ⟨(r,w),rfl⟩)
      obtain ⟨⟨s,v⟩,hv⟩ := ht
      apply (ker _).mpr
      have eq : K v = (M.val ((r • y.val,0),w)).2 := congrArg Prod.snd hv
      change (M.val ((r • y.val,0),w)).2 ∈ normal P.M P.b.emb x
      rw [← eq,hd]
      exact (D v).property

  refine ⟨(hz _).mpr ⟨1,0,by rw [one_smul]; rfl⟩,?_,?_⟩
  · intro u v hu h
    obtain ⟨r,w,hw⟩ := (hz ((u,v),0)).mp h
    have he : (r • y.val,(0 : N k)) = (u,v) := congrArg Prod.fst hw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [inner_smul_right,unitInner,mul_one] at hu
    rw [hu,zero_smul]
    exact ⟨rfl,rfl⟩
  · apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      exact inT _
    intro v hv
    obtain ⟨⟨a,w⟩,hw⟩ := M.property.2 (0,v)
    refine ⟨a,?_⟩
    have eq : R (a,w) = v := by
      change Q (M.val (a,w)).2 = v
      rw [hw]
      exact onT _ hv
    have ez : R (0,w) = 0 := (hz _).mpr ⟨0,w,by rw [zero_smul]; rfl⟩
    change R (a,0) = v
    rw [← add_zero (R (a,0)),← ez,← map_add,show (a,(0 : V l)) + (0,w) = (a,w) by simp,eq]

lemma projectEnd {A : ListData P x d m} {i : Fin m} {y : S k}
    {K : V l →L[ℝ] V P.b.ambient} {L : Stable P l}
    (h : BoundaryValue A i y K L) (Q : V P.b.ambient →L[ℝ] V P.b.ambient)
    (onT : ∀ v ∈ LinearMap.range (derivative P.M P.b.emb (foot A i y)), Q v = v)
    (u v : N k) (hu : inner ℝ y.val u = 0) :
    project Q L.val (u,v) = derivative P.M P.b.emb (foot A i y) (tubeD A i y (u,v)) := by
  change Q (L.val ((u,v),0)).2 = _
  rw [h,slice,hu,zero_smul,sub_zero,map_zero,add_zero]
  exact onT _ ⟨_,rfl⟩

def ExactAt (A : ListData P x d m) (i : Fin m) (y : S k)
    (W : T k →L[ℝ] V P.b.ambient) : Prop :=
  ∀ u v : N k, inner ℝ y.val u = 0 →
    W (u,v) = derivative P.M P.b.emb (foot A i y) (tubeD A i y (u,v))

lemma oneFrame (hk : 2 ≤ k) (A B : ListData P x d m) (F : Family P.M k m)
    (hc : cores A B F) (ho : sameOrientation A B) (i : Fin m) :
    ∃ W : C(Time × S k,T k →L[ℝ] V P.b.ambient),
      (∀ z, FullAt P (atCore (P := P) F z.1 (i,z.2)) z.2 (W z)) ∧
      (∀ y, ExactAt A i y (W (0,y))) ∧ ∀ y, ExactAt B i y (W (1,y)) := by
  let f := fun z : Time × S k => atCore (P := P) F z.1 (i,z.2)
  obtain ⟨cf,Z,h₀,h₁⟩ := movieTriv A B F hc i
  obtain ⟨K,hk',_⟩ := normalFamily (R := P) f cf Z
  let D (z : Time × S k) : NormalCoord P (A.l i) (f z) :=
    (Z.coord z).trans (P.b.iso (f z)).symm
  have ha := nullEnd A i _ (cf.comp (continuous_const.prodMk continuous_id)) _ h₀
    (fun y => K (0,y)) (fun y => hk' (0,y))
  have hb := nullEnd B i _ (cf.comp (continuous_const.prodMk continuous_id)) _ h₁
    (fun y => K (1,y)) (fun y => hk' (1,y))
  obtain ⟨L,la,lb⟩ := stableMovie hk A B ho i f cf h₀.1 h₁.1 K D hk' ha hb
  obtain ⟨M,hm,act⟩ := straighten hk A B i f K D hk' L la lb
  obtain ⟨Q,hq⟩ := tangentProjector P
  let W (z : Time × S k) := project (Q (f z)) (M z).val
  have cw : Continuous W := by
    apply continuous_clm_apply.mpr
    intro w
    exact (Q.continuous.comp cf).clm_apply
      (M.continuous.subtype_val.clm_apply (continuous_const (y := (w,0)))).snd
  refine ⟨⟨W,cw⟩,fun z => projectFull _ _ _ (hq _).1 (hq _).2.1 (hq _).2.2
    (K z) (D z) (hk' z) (M z) (act z),?_,?_⟩
  · intro y
    change ExactAt A i y (project (Q (f (0,y))) (M (0,y)).val)
    rw [hm (0,y) (Or.inl rfl),show f (0,y) = _ from h₀.1 y]
    exact projectEnd (la y) _ (hq _).2.1
  · intro y
    change ExactAt B i y (project (Q (f (1,y))) (M (1,y)).val)
    rw [hm (1,y) (Or.inr rfl),show f (1,y) = _ from h₁.1 y]
    exact projectEnd (lb y) _ (hq _).2.1
end Assembly


/-- Clamp the two short collars. Any time that moves stays in the same
original collar as its image. -/
lemma retime {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a : ℝ) (r : C(Time,Time)), 0 < a ∧
      (∀ t : Time, t.val ≤ a → r t = 0) ∧ (∀ t : Time, 1-a ≤ t.val → r t = 1) ∧
      ∀ t : Time, r t = t ∨ (t.val ≤ δ ∧ (r t).val ≤ δ) ∨
        (1-δ ≤ t.val ∧ 1-δ ≤ (r t).val) := by
  let a := min (δ/2) (1/4)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have hd : 2*a ≤ δ := by linarith [show a ≤ δ/2 from min_le_left _ _]
  have hs : 4*a ≤ 1 := by linarith [show a ≤ 1/4 from min_le_right _ _]
  let p (t : Time) := max (min t.val (2*t.val - 2*a)) (2*t.val - 1 + 2*a)
  let r : C(Time,Time) := ⟨fun t => clip (p t),by unfold p; fun_prop⟩
  refine ⟨a,r,ha,?_,?_,?_⟩
  · intro t ht
    have hp : p t ≤ 0 := max_le (min_le_of_right_le (by linarith)) (by linarith)
    exact Set.projIcc_of_le_left zero_le_one hp
  · intro t ht
    have hp : 1 ≤ p t := le_max_of_le_right (by linarith)
    exact Set.projIcc_of_right_le zero_le_one hp
  intro t
  have eq : (r t).val = max 0 (min 1 (p t)) := rfl
  have ht := t.property
  rcases lt_trichotomy (r t).val t.val with h|h|h
  · have le : t.val ≤ δ := by
      by_contra! hl
      have hp : t.val ≤ p t := le_max_of_le_left (le_min le_rfl (by linarith))
      exact h.not_ge (by rw [eq]; exact le_max_of_le_right (le_min ht.2 hp))
    exact Or.inr (Or.inl ⟨le,h.le.trans le⟩)
  · exact Or.inl (Subtype.ext h)
  · have le : 1-δ ≤ t.val := by
      by_contra! hl
      have hp : p t ≤ t.val := max_le (min_le_left _ _) (by linarith)
      exact h.not_ge (by rw [eq]; exact max_le ht.1 (min_le_of_right_le hp))
    exact Or.inr (Or.inr ⟨le,le.trans h.le⟩)

theorem formal : MovieFormalSpec.formal := by
  intro X ξ k m hk P x d A B F hi hc ho
  obtain ⟨δ,hδ,fa,fb⟩ := hi.2
  obtain ⟨a,r,ha,ra,rb,hr⟩ := retime hδ
  choose W full wa wb using oneFrame hk A B F hc ho
  let Z : FramesOver P m := fun i => ⟨fun z => W i (r z.1,z.2),
    (W i).continuous.comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨Z,?_,a,ha,?_,?_⟩
  · intro i t y
    have eq : atCore (P := P) F (r t) (i,y) = atCore (P := P) F t (i,y) := by
      rcases hr t with h|⟨h,h'⟩|⟨h,h'⟩
      · rw [h]
      · exact (fa _ h' _ _).trans (fa _ h _ _).symm
      · exact (fb _ h' _ _).trans (fb _ h _ _).symm
    rw [← eq]
    exact full i (r t,y)
  · intro t ht i y
    change ExactAt A i y (W i (r t,y))
    rw [ra t ht]
    exact wa i y
  · intro t ht i y
    change ExactAt B i y (W i (r t,y))
    rw [rb t ht]
    exact wb i y

end IndexGeometry.TOP08.MovieFormal

