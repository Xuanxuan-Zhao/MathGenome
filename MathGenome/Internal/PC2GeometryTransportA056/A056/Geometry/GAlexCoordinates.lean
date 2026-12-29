import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GAlexCoordinates
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAlexMatrix
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAlexSpectral
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFirstMixed
import Batteries.Tactic.OpenPrivate

noncomputable section
open Module MeasureTheory Filter Topology
open scoped Classical
namespace A056.Geometry.GAlexCoordinates
open FanVolume
open private mapped planeRank swapFirst consActual from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAlexMatrix
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : ConvexBody V} {m : ℕ}

private lemma actualPair {B : Form K (m+2)} (hb : Agrees K B)
    {P Q : ConvexBody V} (hp : Actual K P) (hq : Actual K Q)
    {C : Fin m → ConvexBody V} (hc : ∀ j, Actual K (C j)) :
    B (Fin.cons (supportCoordinates K P) (Fin.cons (supportCoordinates K Q)
      (supportCoordinates K ∘ C))) = mixedVolume (Fin.cons P (Fin.cons Q C)) := by
  rw [← Fin.comp_cons, ← Fin.comp_cons]
  apply hb
  intro j
  cases j using Fin.cases with
  | zero => simpa using hp
  | succ j =>
    cases j using Fin.cases with
    | zero => simpa using hq
    | succ j => simpa using hc j

private lemma planar (hd : finrank ℝ V = 2) {B : Form K 2} (hb : Agrees K B)
    (c : Fin 0 → Coord K) {x y : Coord K}
    (hx : x ∈ actualSupportVectors K) (hy : y ∈ actualSupportVectors K) :
    let b := fun u v : Coord K => B (Fin.cons u (Fin.cons v c))
    b x x * b y y ≤ b x y ^ 2 := by
  obtain ⟨_,P,hp,hfp,rfl⟩ := hx
  obtain ⟨_,Q,hq,hfq,rfl⟩ := hy
  let C : Fin 0 → ConvexBody V := fun _ => P
  have hc : ∀ j, Actual K (C j) := fun j => Fin.elim0 j
  have p : Actual K P := ⟨hp,hfp⟩
  have q : Actual K Q := ⟨hq,hfq⟩
  dsimp only
  rw [show c = supportCoordinates K ∘ C from Subsingleton.elim _ _,
    actualPair hb p p hc, actualPair hb q q hc, actualPair hb p q hc]
  have diag (R : ConvexBody V) :
      (Fin.cons R (Fin.cons R C) : Fin 2 → ConvexBody V) = fun _ => R := by
    funext j
    fin_cases j <;> rfl
  have off : (Fin.cons P (Fin.cons Q C) : Fin 2 → ConvexBody V) =
      Function.update (fun _ => Q) 0 P := by
    funext j
    fin_cases j <;> simp
  rw [diag,diag,mixedVolume_diagonal hd,mixedVolume_diagonal hd,off]
  have h := (first_mixed hd (by decide) Q P hq.2 0).1
  norm_num [← Real.sqrt_eq_rpow] at h
  have t := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_comm] at t
  exact t

private lemma extend (hd : finrank ℝ V = m+2) (hk : IsSimplePolytope (K : Set V))
    {B : Form K (m+2)} (hb : Agrees K B) (c : Fin m → Coord K)
    (x y : Coord K) (hy : y ∈ actualSupportVectors K) :
    let b := fun u v : Coord K => B (Fin.cons u (Fin.cons v c))
    (∀ z ∈ actualSupportVectors K, b z z * b y y ≤ b z y ^ 2) →
    b x x * b y y ≤ b x y ^ 2 := by
  intro b h
  have ht : Tendsto (fun t : ℝ => y + t • x) (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous (fun t : ℝ => y + t • x) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  obtain ⟨t,ha,htp⟩ := ((ht.eventually ((GFanPerturb.actualOpen K (by omega) hk).eventually_mem hy)).and
    self_mem_nhdsWithin).exists
  have tp : 0 < t := htp
  have lin (z) : b (y + t • x) z = b y z + t * b x z := by
    unfold b
    rw [← MultilinearMap.curryLeft_apply, map_add, map_smul]
    simp
  have sym (u v) : b u v = b v u := swapFirst (symmetric hd hk hb) v u c
  have r := h _ ha
  rw [lin, sym y (y + t • x), sym x (y + t • x), lin, lin, sym y x] at r
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
  linarith only [r]

private def Step (n : ℕ) : Prop :=
  ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W], Module.finrank ℝ W = n+2 →
    ∀ L : ConvexBody W, IsSimplePolytope (L : Set W) →
    ∀ B : Form L (n+2), Agrees L B →
    ∀ c : Fin n → Coord L, (∀ j, c j ∈ actualSupportVectors L) →
    ∀ x y : Coord L, y ∈ actualSupportVectors L →
      let b := fun u v : Coord L => B (Fin.cons u (Fin.cons v c))
      b x x * b y y ≤ b x y ^ 2

private lemma weight {n h w f q : ℝ} (hn : 0 < n) (hh : 0 < h) (hw : 0 < w)
    (e : q * w ≤ f ^ 2) :
    h * q ≤ n * (w / (n * h) * (h * f / w) * (h * f / w)) := by
  field_simp
  nlinarith

omit [MeasurableSpace V] [BorelSpace V] in
private lemma exchange {B : Form K (m+3)} (hs : Symm B)
    (x h : Coord K) (c : Fin m → Coord K) :
    B (Fin.cons x (Fin.cons x (Fin.cons h c))) =
    B (Fin.cons h (Fin.cons x (Fin.cons x c))) := by
  rw [← hs (Fin.cons h (Fin.cons x (Fin.cons x c))) (Equiv.swap 0 (Fin.succ (Fin.succ 0)))]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_succ, Fin.cons_zero]
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succ_ne_zero,
        (Fin.succ_ne_zero _).symm, Fin.succ_inj, ite_false, Fin.cons_zero, Fin.cons_succ]
    | succ l =>
      cases l using Fin.cases with
      | zero => simp only [Function.comp_apply, Equiv.swap_apply_right, Fin.cons_succ, Fin.cons_zero]
      | succ r =>
        simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succ_ne_zero, Fin.succ_inj,
          ite_false, Fin.cons_succ]

set_option maxHeartbeats 1200000 in
private lemma centered (ih : Step m)
    (hd : finrank ℝ V = m+3) (hk : IsSimplePolytope (K : Set V))
    {B : Form K (m+3)} (hb : Agrees K B)
    (H : ConvexBody V) (C : Fin m → ConvexBody V) (hH : Actual K H)
    (hh : ∀ i, 0 < supportCoordinates K H i) (hC : ∀ j, Actual K (C j)) :
    let h := supportCoordinates K H
    let c : Fin (m+1) → Coord K := Fin.cons h (supportCoordinates K ∘ C)
    let b := fun u v : Coord K => B (Fin.cons u (Fin.cons v c))
    ∀ x y, y ∈ actualSupportVectors K → b x x * b y y ≤ b x y ^ 2 := by
  obtain ⟨D,face,r⟩ := GAlexMatrix.matrix hd K hk B hb H C hH hh hC
  intro h c b
  let f := fun (i : unitFacetNormals K) (x : Coord K) =>
    (D i).B (fun j => (D i).T ((Fin.cons x c : Fin (m+2) → Coord K) j))
  let w := fun i => f i h
  let p := fun i => w i / (((m+3 : ℕ) : ℝ) * h i)
  let dot := fun x y : Coord K => ∑ᶠ i, p i * x i * y i
  obtain ⟨hw,hp,hfin,hne,conn,pos,A,ha,fixh,rep,sa,off⟩ := r
  let : Fintype (unitFacetNormals K) := hfin.fintype
  have : Nonempty (unitFacetNormals K) := hne.to_subtype
  have eq (x y) : weightedPair p x y = dot x y := by
    unfold weightedPair dot
    rw [finsum_eq_sum_of_fintype]
  have bound (x) : b x x ≤ dot (A x) (A x) := by
    have hn : 0 < ((m+3 : ℕ) : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hn
    unfold b c dot
    rw [exchange (symmetric hd hk hb),face,finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [ha]
    apply weight hn (hh i) (hw i)
    have t := ih (planeRank (i := i) hd) (D i).F (D i).simple (D i).B (D i).agrees
      ((D i).T ∘ (supportCoordinates K ∘ C))
      (fun j => mapped (D i) (x := supportCoordinates K (C j)) ⟨hk.1,C j,(hC j).1,(hC j).2,rfl⟩)
      ((D i).T x) ((D i).T h) (mapped (D i) (x := h) ⟨hk.1,H,hH.1,hH.2,rfl⟩)
    have mc (u v : Coord K) :
        (fun j => (D i).T ((Fin.cons u (Fin.cons v (supportCoordinates K ∘ C)) :
          Fin (m+2) → Coord K) j)) =
        (Fin.cons ((D i).T u) (Fin.cons ((D i).T v) ((D i).T ∘ (supportCoordinates K ∘ C))) :
          Fin (m+2) → Coord (D i).F) := by
      rw [← Fin.comp_cons, ← Fin.comp_cons]
      rfl
    change _ * w i ≤ f i x ^ 2
    unfold w f c
    rw [mc, mc, mc]
    exact t
  let M := LinearMap.toMatrix' A
  have mv (x) : M.mulVec x = A x := LinearMap.toMatrix'_mulVec A x
  have path : RidgeAdjacent K ≤ Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < M i j) := by
    intro i j hij
    by_cases e : i = j
    · subst j
      exact .refl
    exact .single ⟨e,(off i j e).2.mpr hij⟩
  intro x y hy
  have t := alexSpectral p M h hp (fun u v => by
      rw [mv,mv,eq,eq]
      exact (sa u v).symm)
    (fun i j e => (off i j e).1)
    (fun i j => Relation.reflTransGen_closed path i j (conn i j)) hh
    ((mv h).trans fixh) (fun u => by
      rw [mv,eq,eq]
      exact (rep u u).symm.le.trans (bound u)) x y (by
      rw [mv,eq]
      exact (pos y hy).trans_eq (rep y y))
  rw [mv,mv,eq,eq,eq] at t
  exact (by rw [show b x x = _ from rep x x, show b y y = _ from rep y y,
    show b x y = _ from rep x y]; exact t)

private lemma translate (hd : finrank ℝ V = m+3) {B : Form K (m+3)} (hb : Agrees K B)
    {H R : ConvexBody V} {C : Fin m → ConvexBody V} (hH : Actual K H)
    (hr : Actual K R) (hc : ∀ j, Actual K (C j))
    {a : V} (e : (H : Set V) = (fun x => x + a) '' (R : Set V))
    {x y : Coord K} (hx : x ∈ actualSupportVectors K) (hy : y ∈ actualSupportVectors K) :
    B (Fin.cons x (Fin.cons y (Fin.cons (supportCoordinates K H) (supportCoordinates K ∘ C)))) =
    B (Fin.cons x (Fin.cons y (Fin.cons (supportCoordinates K R) (supportCoordinates K ∘ C)))) := by
  obtain ⟨_,P,hp,fp,rfl⟩ := hx
  obtain ⟨_,Q,hq,fq,rfl⟩ := hy
  have h (L) (hl : Actual K L) :
      ∀ j, Actual K ((Fin.cons L C : Fin (m+1) → ConvexBody V) j) := by
    intro j
    cases j using Fin.cases with
    | zero => simpa using hl
    | succ j => simpa using hc j
  rw [← Fin.comp_cons, ← Fin.comp_cons (supportCoordinates K) R C,
      actualPair hb ⟨hp,fp⟩ ⟨hq,fq⟩ (h H hH),
      actualPair hb ⟨hp,fp⟩ ⟨hq,fq⟩ (h R hr)]
  apply mixedVolume_translate hd _ _ (Fin.cons 0 (Fin.cons 0 (Fin.cons a (fun _ => 0))))
  intro j
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_succ, Fin.cons_zero] using e
      | succ j => simp

private lemma allDimensions (n : ℕ) : Step n := by
  induction n with
  | zero =>
    intro W _ _ _ _ _ hd L hk B hb c _ x y hy
    exact extend hd hk hb c x y hy (fun _ hz => planar hd hb c hz hy)
  | succ m ih =>
    intro W _ _ _ _ _ hd L hk B hb c hc x y hy
    apply extend hd hk hb c x y hy
    intro z hz
    obtain ⟨_,R,hr,fr,er⟩ := hc 0
    choose C hf using fun j : Fin m => (hc j.succ).2
    have hC : ∀ j, Actual L (C j) := fun j => ⟨(hf j).1,(hf j).2.1⟩
    have ec : c = Fin.cons (supportCoordinates L R) (supportCoordinates L ∘ C) := by
      funext j
      cases j using Fin.cases with
      | zero => simpa using er
      | succ j => simpa using (hf j).2.2
    obtain ⟨H,hH,⟨a,e⟩,_,hh⟩ := GAlexMatrix.center L R ⟨hr,fr⟩
    have r := centered ih hd hk hb H C hH hh hC z y hy
    have tr {u v : Coord L} (hu : u ∈ actualSupportVectors L) (hv : v ∈ actualSupportVectors L) := translate hd hb hH ⟨hr,fr⟩ hC e hu hv
    dsimp only at r ⊢
    rw [tr hz hz,tr hy hy,tr hz hy] at r
    rw [ec]
    exact r

theorem inequality : GAlexCoordinatesSpec.inequality := by
  intro W _ _ _ _ _ m
  exact allDimensions m (W := W)

end A056.Geometry.GAlexCoordinates
