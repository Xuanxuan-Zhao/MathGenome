import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

noncomputable section
open JointGeometry.Spectra.Specs JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.ThomRing
open ThomLevels ThomRingSpec

theorem signs : evenSigns := by
  intro n p
  rw [Equiv.Perm.sign_prodCongrRight, Fin.prod_univ_two]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;> simp [h]

variable {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame K r N × Std K r → T r N} {A : Tower K T ev}

theorem act_frame (R : ThomRingSpec.Ring A) {m n N : ℕ} (h : m = n)
    (c : Frame K m N) :
    ∃ b : Frame K n N, (∀ w, b.eval w = c.eval (w ∘ finCongr h)) ∧
    ∀ v, R.act (finCongr h) (A.rep c v) = A.rep b (v ∘ (finCongr h).symm) := by
  subst n
  exact ⟨c,fun _ => rfl,fun _ => R.id m _⟩

omit [RCLike K] in
theorem cons_append {r : ℕ} (z : K) (v : Std K r) :
    Fin.append (fun _ : Fin 1 => z) v ∘ (finCongr (Nat.add_comm 1 r)).symm =
    (Fin.cons z v : Std K (r+1)) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Function.comp_apply,show (finCongr (Nat.add_comm 1 r)).symm 0 =
      Fin.castAdd r (0 : Fin 1) by rfl,Fin.append_left,Fin.cons_zero]
  | succ j =>
    rw [Function.comp_apply,show (finCongr (Nat.add_comm 1 r)).symm j.succ =
      Fin.natAdd 1 j by ext; simp; omega,Fin.append_right,Fin.cons_succ]

theorem pre {X Y Z : BasedSpace.{0}} {f g : BasedMap Y Z}
    (h : f.hom.HomotopicRel g.hom {Y.point}) (p : BasedMap X Y) :
    (f.comp p).hom.HomotopicRel (g.comp p).hom {X.point} := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun z => H (z.1,p z.2)
            continuous_toFun := H.continuous.comp
              (continuous_fst.prodMk (p.hom.continuous.comp continuous_snd))
            map_zero_left := fun x => H.map_zero_left _
            map_one_left := fun x => H.map_one_left _
            prop' := ?_ }⟩
  rintro t x (rfl : x = X.point)
  exact H.prop' t _ p.point_eq

theorem fixedSmash {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space (OnePoint X)] [T2Space (OnePoint Y)]
    [T2Space (OnePoint Z)] (f : X → Y) (h : IsProperMap f) :
    ∃ p : BasedMap (smash (compactify X) (compactify Z)) (smash (compactify Y) (compactify Z)),
      ∀ x z, p (pairClass (X := compactify X) (Y := compactify Z)
        (OnePoint.some x) (OnePoint.some z)) =
          pairClass (X := compactify Y) (Y := compactify Z)
            (OnePoint.some (f x)) (OnePoint.some z) := by
  let : T2Space X := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : T2Space Y := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : T2Space Z := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace Y := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : LocallyCompactSpace Z := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  obtain ⟨a,ha,ea⟩ := exteriorOfHausdorff X Z
  obtain ⟨b,hb,eb⟩ := exteriorOfHausdorff Y Z
  have hp := h.prodMap (isProperMap_id (X := Z))
  have hc := OnePoint.continuous_map hp.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp hp).2)
  refine ⟨⟨⟨fun x => b.symm (OnePoint.map (Prod.map f id) (a x)),
    b.symm.continuous.comp (hc.comp a.continuous)⟩,?_⟩,?_⟩
  · exact b.symm_apply_eq.mpr (by rw [ha,OnePoint.map_infty,hb])
  · intro x z
    exact b.symm_apply_eq.mpr (by rw [ea,OnePoint.map_some,eb]; rfl)

theorem outside {r N : ℕ} (a : Frame K r N) (v : Std K r) {i : ℕ} (hi : N ≤ i) :
    a.eval v i = 0 := by
  obtain ⟨n,hn,h,_⟩ := a.orth
  exact h v i ((WithTop.coe_le_coe.mp hn).trans hi)

theorem lineBlock {r N : ℕ} (a : Frame K r N) (e : Frame K 1 1)
    (he : ∀ v (j : Fin 1), e.eval v j.val = v j) (c : Frame K (1+r) (N+1))
    (hc : joined (finCongr (Nat.add_comm 1 N)).toEmbedding e a c)
    (b : Frame K (r+1) (N+1))
    (hb : ∀ w, b.eval w = c.eval (w ∘ finCongr (Nat.add_comm 1 r))) : addsLine a b := by
  intro w
  let v := fun j : Fin r => w j.succ
  let z := fun _ : Fin 1 => w 0
  have eq : w ∘ finCongr (Nat.add_comm 1 r) = Fin.append z v := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      fin_cases i
      rfl
    · rw [Fin.append_right,Function.comp_apply]
      exact congrArg w (Fin.ext (by simp))
  have hh (j : Fin (1+N)) :
      b.eval w j.val = Fin.append (fun k : Fin 1 => e.eval z k.val)
        (fun k : Fin N => a.eval v k.val) j := by
    rw [hb,eq]
    exact (hc z v ((finCongr (Nat.add_comm 1 N)).toEmbedding j)).trans
      ((finCongr (Nat.add_comm 1 N)).toEmbedding.injective.extend_apply _ _ _)
  constructor
  · exact (hh (Fin.castAdd N (0 : Fin 1))).trans ((Fin.append_left _ _ _).trans (he z 0))
  · intro j
    by_cases h : j < N
    · have t := hh (Fin.natAdd 1 (⟨j,h⟩ : Fin N))
      rw [Fin.append_right,Fin.val_natAdd,Nat.add_comm 1 j] at t
      exact t
    · rw [outside b _ (by omega),outside a _ (by omega)]

theorem compareShift (R : ThomRingSpec.Ring A) (blocks : A.blocks)
    (proper : IsProperMap (ev 1 1)) : comparison R := by
  intro r N X
  let : ∀ n m, T2Space (OnePoint (T n m)) := A.haus
  let : T2Space (Frame K 1 1) := frameHausdorff
  obtain ⟨e,he,ηe⟩ := R.standard 1
  let q := (Homeomorph.piUnique (fun _ : Fin 1 => K)).symm
  have hp : IsProperMap (fun z : K => (e,q z)) :=
    isProperMap_of_comp_of_t2 (continuous_const.prodMk q.continuous)
      continuous_snd q.isProperMap
  obtain ⟨p,hp'⟩ := fixedSmash (Z := T r N) _ (proper.comp hp)
  obtain ⟨F,hF,H⟩ := blocks 1 r 1 N
  obtain ⟨L,i,hi⟩ := R.product 1 r 1 N
  let j := (finCongr (Nat.add_comm 1 N)).toEmbedding
  let k := R.act (finCongr (Nat.add_comm 1 r))
  refine ⟨k.comp ((F L i).comp p),k.comp ((F (N+1) j).comp p),
    (pre (f := F L i) (g := F (N+1) j) (H _ _ i j) p).comp_continuousMap k.hom,?_⟩
  intro a
  obtain ⟨c,hc,ec⟩ := hF (N+1) j e a
  obtain ⟨b,hb,eb⟩ := act_frame R (Nat.add_comm 1 r) c
  refine ⟨b,lineBlock a e he c hc b hb,?_⟩
  intro v z x
  have hx : p x = pairClass (X := compactify (T 1 1)) (Y := compactify (T r N))
      (OnePoint.some (ev 1 1 (e,fun _ => z))) (OnePoint.some (ev r N (a,v))) :=
    hp' z (ev r N (a,v))
  constructor
  · obtain ⟨c₁,h₁,e₁⟩ := hF L i e a
    obtain ⟨c₂,h₂,e₂⟩ := hi e a
    have eq : c₁ = c₂ := by
      have eq' : c₁.eval = c₂.eval := by
        apply LinearMap.ext
        intro w
        obtain ⟨⟨u,t⟩,rfl⟩ := (appendEquiv (K := K) (r := 1) (s := r)).surjective w
        funext l
        by_cases hl : l < L
        · exact (h₁ u t ⟨l,hl⟩).trans (h₂ u t ⟨l,hl⟩).symm
        · rw [outside c₁ _ (by omega),outside c₂ _ (by omega)]
      cases c₁; cases c₂; congr
    subst c₂
    change k (F L i (p x)) = k (R.mul 1 r (R.η 1 (OnePoint.some (fun _ => z))) (A.rep a v))
    rw [hx,ηe,e₁,e₂]
  · change R.act _ (F (N+1) j (p x)) = _
    rw [hx,ec,eb,cons_append]

open TopologicalSpace Topology
open private continuous_to_kification compactlyGenerated_interval_prod from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def action (R : ThomRingSpec.Ring A) (r : ℕ) (z : OnePoint K) (x : A.level r) :=
  R.act (finCongr (Nat.add_comm 1 r))
    (R.mul 1 r (R.η 1 ((Homeomorph.piUnique (fun _ : Fin 1 => K)).symm.onePointCongr z)) x)

theorem action_infty (R : ThomRingSpec.Ring A) (r : ℕ) (x : A.level r) :
    action R r ∞ x = A.pt (r+1) := by
  change R.act _ (R.mul 1 r (R.η 1 (compactify (Std K 1)).point) x) = _
  rw [BasedMap.point_eq,show (A.level 1).point = A.pt 1 from rfl,R.left]
  exact BasedMap.point_eq _

theorem action_pt (R : ThomRingSpec.Ring A) (r : ℕ) (z : OnePoint K) :
    action R r z (A.level r).point = (A.level (r+1)).point := by
  unfold action
  rw [show (A.level r).point = A.pt r from rfl,R.right]
  exact BasedMap.point_eq _

theorem action_cont (R : ThomRingSpec.Ring A) (r : ℕ) {D : Type}
    [TopologicalSpace D] [UCompactlyGeneratedSpace.{0} D]
    {f : D → OnePoint K} {g : D → A.level r} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => action R r (f p) (g p) := by
  let h := (Homeomorph.piUnique (fun _ : Fin 1 => K)).symm.onePointCongr
  have c : Continuous (Y := Spaces.product (A.level 1) (A.level r))
      (fun p => (R.η 1 (h (f p)),g p)) := by
    apply continuous_from_uCompactlyGeneratedSpace
    intro B b
    exact continuous_to_kification (K := B)
      ⟨_,(((R.η 1).hom.continuous.comp (h.continuous.comp hf)).prodMk hg).comp b.continuous⟩
  exact (R.act (finCongr (Nat.add_comm 1 r))).hom.continuous.comp ((R.cont 1 r).comp c)

theorem realStructure {Z : ℕ → ℕ → Type} [∀ n m, TopologicalSpace (Z n m)]
    {q : ∀ n m, Frame ℝ n m × Std ℝ n → Z n m} {B : Tower ℝ Z q} (R : ThomRingSpec.Ring B) (r : ℕ) :
    ∃ d : BasedMap (suspension (B.level r)) (B.level (r+1)),
    ∀ (t : I), t ≠ 0 → t ≠ 1 → ∀ x,
      d (suspMk _ t x) = shift R r (chart t) x := by
  obtain ⟨e,he,ee⟩ := lineFormulaTheorem Unit
  let k := (Homeomorph.prodUnique ℝ Unit).onePointCongr
  let f := fun t => k (e (suspMk (compactify Unit) t (OnePoint.some ())))
  have hf : Continuous f := k.continuous.comp (e.continuous.comp
    ((continuous_suspMk _).comp (continuous_id.prodMk continuous_const)))
  have h (t : I) (ht : t = 0 ∨ t = 1) : f t = ∞ := by
    unfold f
    rw [suspMk_eq_point (X := compactify Unit) (x := OnePoint.some ()) (ht.imp_right Or.inl),he]
    rfl
  let : UCompactlyGeneratedSpace.{0} (B.level r) := (B.cg r).1
  let : UCompactlyGeneratedSpace.{0} (I × B.level r) := compactlyGenerated_interval_prod
  refine ⟨suspDesc ⟨_,action_cont R r (hf.comp (continuous_fst (Y := B.level r))) continuous_snd⟩
    ?_,?_⟩
  · rintro ⟨t,x⟩ (h₀|h₁|hx)
    · exact (congrArg (fun z => action R r z x) (h t (.inl h₀))).trans (action_infty _ _ _)
    · exact (congrArg (fun z => action R r z x) (h t (.inr h₁))).trans (action_infty _ _ _)
    · exact (congrArg (action R r (f t)) hx).trans (action_pt _ _ _)
  · intro t ht ht' x
    change action R r (k (e _)) x = _
    rw [ee t ht ht']
    rfl

theorem doubleDesc {X Y : BasedSpace.{0}} (f : I → I → X → Y)
    (hf : Continuous fun p : I × I × X => f p.1 p.2.1 p.2.2)
    (h : ∀ t u x, t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1 ∨ x = X.point → f t u x = Y.point) :
    ∃ d : BasedMap (suspension (suspension X)) Y, ∀ t u x,
      d (suspMk _ t (suspMk X u x)) = f t u x := by
  let g (t : I) : BasedMap (suspension X) Y :=
    suspDesc ⟨_,hf.comp (continuous_const (y := t) |>.prodMk continuous_id)⟩
      (fun p hp => h _ _ _ (.inr (.inr hp)))
  have hg : Continuous fun p : I × suspension X => g p.1 p.2 := by
    have q : IsQuotientMap (fun p : I × X => suspMk X p.1 p.2) := isQuotientMap_quot_mk
    exact q.continuous_lift_prod_right hf
  refine ⟨suspDesc ⟨_,hg⟩ ?_,fun _ _ _ => rfl⟩
  rintro ⟨t,x⟩ ht
  change g t x = _
  rcases ht with h₀|h₁|hx
  · induction x using Quot.inductionOn with
    | _ p => exact h t p.1 p.2 (.inl h₀)
  · induction x using Quot.inductionOn with
    | _ p => exact h t p.1 p.2 (.inr (.inl h₁))
  · exact (congrArg (g t).hom hx).trans (g t).point_eq

theorem complexStructure {B : Utower} (R : ThomRingSpec.Ring B) (r : ℕ) :
    ∃ d : BasedMap (suspension (suspension (B.level r))) (B.level (r+1)),
    ∀ (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d (suspMk _ t (suspMk _ u x)) = shift R r ⟨chart t,chart u⟩ x := by
  obtain ⟨e,he,ee⟩ := complexLineFormula Unit
  let k := (Homeomorph.prodUnique ℂ Unit).onePointCongr
  let X := compactify Unit
  let w : X := OnePoint.some ()
  let f := fun t u => k (e (suspMk (suspension X) t (suspMk X u w)))
  have hf : Continuous fun p : I × I => f p.1 p.2 :=
    k.continuous.comp (e.continuous.comp ((continuous_suspMk _).comp
      (continuous_fst.prodMk ((continuous_suspMk X).comp
        (continuous_snd.prodMk continuous_const)))))
  have h (t u : I) (ht : t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1) : f t u = ∞ := by
    have eq : suspMk (suspension X) t (suspMk X u w) = (suspension (suspension X)).point :=
      suspMk_eq_point (ht.imp_right (Or.imp_right fun hu =>
        suspMk_eq_point (hu.imp_right Or.inl)))
    exact congrArg k ((congrArg e eq).trans he)
  let : UCompactlyGeneratedSpace.{0} (B.level r) := (B.cg r).1
  let : UCompactlyGeneratedSpace.{0} (I × B.level r) := compactlyGenerated_interval_prod
  let : UCompactlyGeneratedSpace.{0} (I × I × B.level r) := compactlyGenerated_interval_prod
  obtain ⟨d,hd⟩ := doubleDesc (X := B.level r) (Y := B.level (r+1))
    (fun t u x => action R r (f t u) x)
    (action_cont R r (hf.comp (continuous_fst.prodMk continuous_snd.fst)) continuous_snd.snd)
    (by
      intro t u x hx
      by_cases hp : x = (B.level r).point
      · subst x; exact action_pt _ _ _
      rw [h t u (by tauto)]
      exact action_infty _ _ _)
  refine ⟨d,?_⟩
  intro t u ht ht' hu hu' x
  rw [hd]
  have eq : f t u = OnePoint.some (⟨chart t,chart u⟩ : ℂ) :=
    congrArg k (ee t u ht ht' hu hu' ())
  rw [eq]
  rfl

theorem orientedOfRing {B : SOtower} (R : ThomRingSpec.Ring B) : oriented := by
  choose d hd using realStructure R
  exact ⟨B,R,d,B.reduction,soBlocks B,compareShift R (soBlocks B)
    (properEvaluation (Models.oriented 1 1) (orientedTotalHaus 1 1)),hd⟩

def first (K : Type) [RCLike K] (r : ℕ) : Frame K r r :=
  frameOfLinear LinearMap.id (fun _ _ => rfl)

theorem first_eval {r : ℕ} (v : Std K r) (j : Fin r) :
    (first K r).eval v j.val = v j := Models.zeroPad_fin v j

theorem unitMaps (B : Tower K T ev) (hp : ∀ r N, IsProperMap (ev r N)) (r : ℕ) :
    ∃ u : BasedMap (compactify (Std K r)) (B.level r),
    ∀ v, u (OnePoint.some v) = B.rep (first K r) v := by
  let : T2Space (Frame K r r) := frameHausdorff
  let : T2Space (OnePoint (T r r)) := B.haus r r
  let : T2Space (T r r) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (T r r) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  have h : IsProperMap (fun v : Std K r => (first K r,v)) :=
    isProperMap_of_comp_of_t2 (continuous_const.prodMk continuous_id)
      continuous_snd isProperMap_id
  have p := (hp r r).comp h
  have hc := OnePoint.continuous_map p.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp p).2)
  exact ⟨⟨⟨_,((B.U r).emb r).continuous.comp hc⟩,B.basedInc r r⟩,fun _ => rfl⟩

theorem extend_rep (B : Tower K T ev) {r N M : ℕ} (h : N ≤ M)
    (a : Frame K r N) (v : Std K r) :
    B.rep (extend (WithTop.coe_le_coe.mpr h) a) v = B.rep a v := by
  induction M,h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    let b := extend (WithTop.coe_le_coe.mpr hm) a
    exact (congrArg ((B.U r).inc (m+1)) (B.step r m b v).symm).trans
      (((B.U r).compat m (OnePoint.some (ev r m (b,v)))).trans ih)

theorem same_rep (B : Tower K T ev) {r N M : ℕ} {a : Frame K r N} {b : Frame K r M}
    (h : ∀ v i, a.eval v i = b.eval v i) (v : Std K r) : B.rep a v = B.rep b v := by
  have aux (x y : Frame K r (N+M)) (he : x.eval = y.eval) : x = y := by
    cases x; cases y; congr
  rw [← extend_rep B (Nat.le_add_right N M) a v,← extend_rep B (Nat.le_add_left M N) b v]
  exact congrArg (fun c : Frame K r (N+M) => B.rep c v)
    (aux _ _ (LinearMap.ext fun w => funext (h w)))

theorem level_cases (B : Tower K T ev) (hs : ∀ r N, Function.Surjective (ev r N))
    {r : ℕ} (x : B.level r) :
    x = B.pt r ∨ ∃ (N : ℕ) (a : Frame K r N) (v : Std K r), x = B.rep a v := by
  obtain ⟨N,y,hy⟩ := (B.U r).cover x
  induction y using OnePoint.rec with
  | infty => exact Or.inl (hy.symm.trans (B.basedInc r N))
  | coe y =>
    obtain ⟨⟨a,v⟩,rfl⟩ := hs r N y
    exact Or.inr ⟨N,a,v,hy.symm⟩

/-- A common finite stage detects equality of Thom representatives. -/
theorem common (B : Tower K T ev) {r N M : ℕ} {a : Frame K r N} {b : Frame K r M}
    {v w : Std K r} (h : B.rep a v = B.rep b w) :
    ev r (N+M) (extend (WithTop.coe_le_coe.mpr (Nat.le_add_right N M)) a,v) =
    ev r (N+M) (extend (WithTop.coe_le_coe.mpr (Nat.le_add_left M N)) b,w) := by
  apply OnePoint.coe_injective
  apply ((B.U r).emb (N+M)).injective
  exact (extend_rep B (Nat.le_add_right N M) a v).trans (h.trans (extend_rep B (Nat.le_add_left M N) b w).symm)

theorem rep_ne (B : Tower K T ev) {r N : ℕ} (a : Frame K r N) (v : Std K r) :
    B.rep a v ≠ B.pt r := by
  intro h
  exact OnePoint.coe_ne_infty _ (((B.U r).emb N).injective (h.trans (B.basedInc r N).symm))

theorem rows_ext {r N M : ℕ} {a : Frame K r N} {b : Frame K r M}
    (h : ∀ v (d : ℕ) (i : Fin r), a.eval v (i.val + r*d) = b.eval v (i.val + r*d)) :
    ∀ v j, a.eval v j = b.eval v j := by
  intro v j
  by_cases hr : r = 0
  · subst r
    rw [Subsingleton.elim v 0,map_zero,map_zero]
  simpa only [Nat.mod_add_div] using h v (j/r) ⟨j%r,Nat.mod_lt j (by omega)⟩

variable {r s N M L : ℕ}

/-- Row d is the d-th copy of the indexing space in its countable sum. -/
def RowSum (a : Frame K r N) (b : Frame K s M) (c : Frame K (r+s) L) : Prop :=
  ∀ (v : Std K r) (w : Std K s) (d : ℕ),
    (fun i : Fin (r+s) => c.eval (Fin.append v w) (i.val+(r+s)*d)) =
    Fin.append (fun i : Fin r => a.eval v (i.val+r*d))
      (fun j : Fin s => b.eval w (j.val+s*d))

theorem uniqueRowSum (B : Tower K T ev) {N' M' L' : ℕ}
    {a : Frame K r N} {b : Frame K s M} {c : Frame K (r+s) L}
    {a' : Frame K r N'} {b' : Frame K s M'} {c' : Frame K (r+s) L'}
    (h : RowSum a b c) (h' : RowSum a' b' c') (ea : a.eval = a'.eval)
    (eb : b.eval = b'.eval) (v : Std K (r+s)) : B.rep c v = B.rep c' v := by
  apply same_rep
  apply rows_ext
  intro u d i
  obtain ⟨⟨x,y⟩,rfl⟩ := (appendEquiv (K := K) (r := r) (s := s)).surjective u
  have e := h x y d
  rw [ea,eb] at e
  exact congrFun (e.trans (h' x y d).symm) i

def Placement (r s : ℕ) {N M L : ℕ} (i : Fin (N+M) ↪ Fin L) (K : Type) [RCLike K] : Prop :=
  ∀ (a : Frame K r N) (b : Frame K s M) (c : Frame K (r+s) L), joined i a b c → RowSum a b c

def Placements (K : Type) [RCLike K] (r s : ℕ) : Prop :=
  ∀ N M : ℕ, ∃ (L : ℕ) (i : Fin (N+M) ↪ Fin L), Placement r s (N := N) (M := M) i K

theorem row_well_defined (B : Tower K T ev) (hb : B.blocks) (pl : Placements K r s)
    {N' M' L' : ℕ} {a : Frame K r N} {b : Frame K s M} {c : Frame K (r+s) L}
    {a' : Frame K r N'} {b' : Frame K s M'} {c' : Frame K (r+s) L'}
    {v v' : Std K r} {w w' : Std K s}
    (h : RowSum a b c) (h' : RowSum a' b' c')
    (ha : B.rep a v = B.rep a' v') (he : B.rep b w = B.rep b' w') :
    B.rep c (Fin.append v w) = B.rep c' (Fin.append v' w') := by
  obtain ⟨l,i,hi⟩ := pl (N+N') (M+M')
  obtain ⟨F,hF,_⟩ := hb r s (N+N') (M+M')
  obtain ⟨x,hx,ex⟩ := hF l i (extend (WithTop.coe_le_coe.mpr (Nat.le_add_right N N')) a)
    (extend (WithTop.coe_le_coe.mpr (Nat.le_add_right M M')) b)
  obtain ⟨y,hy,ey⟩ := hF l i (extend (WithTop.coe_le_coe.mpr (Nat.le_add_left N' N)) a')
    (extend (WithTop.coe_le_coe.mpr (Nat.le_add_left M' M)) b')
  refine (uniqueRowSum B h (hi _ _ _ hx) rfl rfl _).trans (Eq.trans ?_
    (uniqueRowSum B (hi _ _ _ hy) h' rfl rfl _))
  rw [← ex,← ey,common B ha,common B he]

structure Product (B : Tower K T ev) (r s : ℕ) where
  mul : B.level r → B.level s → B.level (r+s)
  cont : Continuous (X := Spaces.product (B.level r) (B.level s)) (fun p => mul p.1 p.2)
  left : ∀ y, mul (B.pt r) y = B.pt (r+s)
  right : ∀ x, mul x (B.pt s) = B.pt (r+s)
  rep : ∀ {N M L : ℕ} {a : Frame K r N} {b : Frame K s M} {c : Frame K (r+s) L},
    RowSum a b c → ∀ v w, mul (B.rep a v) (B.rep b w) = B.rep c (Fin.append v w)

theorem products (B : Tower K T ev) (hs : ∀ r N, Function.Surjective (ev r N))
    (hb : B.blocks) (pl : Placements K r s) : Nonempty (Product B r s) := by
  have ex (x : B.level r) (y : B.level s) : ∃ z : B.level (r+s),
      ((x = B.pt r ∨ y = B.pt s) → z = B.pt (r+s)) ∧
      ∀ (N M L : ℕ) (a : Frame K r N) (b : Frame K s M) (c : Frame K (r+s) L),
        RowSum a b c → ∀ v w, x = B.rep a v → y = B.rep b w → z = B.rep c (Fin.append v w) := by
    rcases level_cases B hs x with hx|⟨n,a,v,rfl⟩
    · exact ⟨_,fun _ => rfl,fun _ _ _ a _ _ _ v _ h _ =>
        (rep_ne B a v (h.symm.trans hx)).elim⟩
    rcases level_cases B hs y with hy|⟨m,b,w,rfl⟩
    · exact ⟨_,fun _ => rfl,fun _ _ _ _ b _ _ _ w _ h =>
        (rep_ne B b w (h.symm.trans hy)).elim⟩
    obtain ⟨l,i,hi⟩ := pl n m
    have hc := hi a b _ (blockFrame_spec i a b)
    exact ⟨_,fun h => (h.elim (rep_ne B a v) (rep_ne B b w)).elim,
      fun _ _ _ _ _ _ h _ _ e f => row_well_defined B hb pl hc h e f⟩
  choose p h e using ex
  refine ⟨⟨p,?_,fun y => h _ _ (.inl rfl),fun x => h _ _ (.inr rfl),
    fun {_ _ _} {_ _ _} hh v w => e _ _ _ _ _ _ _ _ hh v w rfl rfl⟩⟩
  change Continuous[compactlyGenerated.{0} (B.level r × B.level s), inferInstance] (fun q => p q.1 q.2)
  refine continuous_from_compactlyGenerated _ ?_
  intro D g
  obtain ⟨n,f,hf⟩ := B.reduction r D ⟨_,g.continuous.fst⟩
  obtain ⟨m,k,hk⟩ := B.reduction s D ⟨_,g.continuous.snd⟩
  obtain ⟨l,i,hi⟩ := pl n m
  obtain ⟨F,hF,_⟩ := hb r s n m
  let X := compactify (T r n)
  let Y := compactify (T s m)
  have hc : Continuous (fun d => pairClass (X := X) (Y := Y) (f d) (k d)) := by
    have pq : Continuous (Y := Spaces.product X Y) (fun d => (f d,k d)) :=
      continuous_to_kification (K := D) ⟨_,f.continuous.prodMk k.continuous⟩
    exact @Continuous.comp D (Spaces.product X Y) (smash X Y) _ _ _ _ (fun q => pairClass (X := X) (Y := Y) q.1 q.2) (@continuous_quot_mk (X × Y) (compactlyGenerated.{0} _) _) pq
  apply ((F l i).hom.continuous.comp hc).congr
  intro d
  change F l i (pairClass (X := X) (Y := Y) (f d) (k d)) = p (g d).1 (g d).2
  have u : (B.U r).inc n (f d) = (g d).1 := hf d
  have v : (B.U s).inc m (k d) = (g d).2 := hk d
  rw [← u,← v]
  generalize f d = a
  generalize k d = b
  by_cases ha : a = ∞
  · subst a
    refine Eq.trans ?_ (h _ _ (.inl (B.basedInc r n))).symm
    exact (congrArg (F l i).hom (Quot.sound ⟨Or.inl rfl,Or.inl rfl⟩)).trans (F l i).point_eq
  by_cases hb' : b = ∞
  · subst b
    refine Eq.trans ?_ (h _ _ (.inr (B.basedInc s m))).symm
    exact (congrArg (F l i).hom (Quot.sound ⟨Or.inr rfl,Or.inl rfl⟩)).trans (F l i).point_eq
  obtain ⟨a₁,x,rfl⟩ := splitFinite (evl := ev) (hs r n) a ha
  obtain ⟨b₁,y,rfl⟩ := splitFinite (evl := ev) (hs s m) b hb'
  obtain ⟨c,hc,ec⟩ := hF l i a₁ b₁
  exact (ec x y).trans (e _ _ _ _ _ _ _ _ (hi _ _ _ hc) x y rfl rfl).symm

def Fits (r s : ℕ) {N M L : ℕ} (i : Fin (N+M) ↪ Fin L) : Prop :=
  (∀ d (j : Fin r) (h : j.val+r*d < N),
    (i (Fin.castAdd M ⟨_,h⟩)).val = j.val+(r+s)*d) ∧
  (∀ d (j : Fin s) (h : j.val+s*d < M),
    (i (Fin.natAdd N ⟨_,h⟩)).val = r+j.val+(r+s)*d)

theorem fit (r s N M : ℕ) : ∃ (L : ℕ) (i : Fin (N+M) ↪ Fin L),
    Fits r s (N := N) (M := M) i := by
  by_cases hr : r = 0
  · subst r
    exact ⟨M+N,finAddFlip.toEmbedding,fun _ j => Fin.elim0 j,by simp⟩
  by_cases hs : s = 0
  · subst s
    exact ⟨N+M,Function.Embedding.refl _,fun _ _ _ => rfl,fun _ j => Fin.elim0 j⟩
  let : NeZero r := ⟨hr⟩
  let : NeZero s := ⟨hs⟩
  let : NeZero (r+s) := ⟨by omega⟩
  let f := fun j : Fin N => ((Nat.divModEquiv r) j.val).1
  let g := fun j : Fin M => ((Nat.divModEquiv s) j.val).1
  let a := fun j : Fin N => ((Nat.divModEquiv r) j.val).2
  let b := fun j : Fin M => ((Nat.divModEquiv s) j.val).2
  let u : Fin (N+M) → ℕ × Fin (r+s) := Fin.append
    (fun j => (f j,Fin.castAdd s (a j))) (fun j => (g j,Fin.natAdd r (b j)))
  have inj : Function.Injective u := by
    intro x y
    cases x using Fin.addCases <;> cases y using Fin.addCases <;>
      simp only [u,Fin.append_left,Fin.append_right,Prod.mk.injEq]
    · rintro ⟨h,k⟩
      exact congrArg _ (Fin.ext ((Nat.divModEquiv r).injective
        (Prod.ext h (Fin.castAdd_injective _ _ k))))
    · rintro ⟨_,k⟩; have := congrArg Fin.val k; simp at this; omega
    · rintro ⟨_,k⟩; have := congrArg Fin.val k; simp at this; omega
    · rintro ⟨h,k⟩
      exact congrArg _ (Fin.ext ((Nat.divModEquiv s).injective
        (Prod.ext h (Fin.natAdd_injective _ _ k))))
  let t := (Nat.divModEquiv (r+s)).symm ∘ u
  obtain ⟨l,hl⟩ := (Set.finite_range t).exists_le
  refine ⟨l+1,⟨fun j => ⟨t j,Nat.lt_succ_of_le (hl _ ⟨j,rfl⟩)⟩,fun _ _ e =>
    ((Nat.divModEquiv (r+s)).symm.injective.comp inj) (congrArg Fin.val e)⟩,?_,?_⟩
  · intro d j h
    have e : Nat.divModEquiv r (j.val+r*d) = (d,j) := by
      apply (Nat.divModEquiv r).eq_symm_apply.mp
      simp [Nat.mul_comm,Nat.add_comm]
    change t (Fin.castAdd M ⟨_,h⟩) = _
    simp only [t,Function.comp_apply,u,Fin.append_left,f,a,e]
    simp [Nat.mul_comm,Nat.add_comm]
  · intro d j h
    have e : Nat.divModEquiv s (j.val+s*d) = (d,j) := by
      apply (Nat.divModEquiv s).eq_symm_apply.mp
      simp [Nat.mul_comm,Nat.add_comm]
    change t (Fin.natAdd N ⟨_,h⟩) = _
    simp only [t,Function.comp_apply,u,Fin.append_right,g,b,e]
    simp [Nat.mul_comm,Nat.add_comm]

theorem index_unique {n : ℕ} {i j : Fin n} {d e : ℕ}
    (h : i.val+n*d = j.val+n*e) : i = j ∧ d = e := by
  let : NeZero n := ⟨by omega⟩
  have h' : (d,i) = (e,j) := (Nat.divModEquiv n).symm.injective (by
    simpa [Nat.mul_comm,Nat.add_comm] using h)
  exact ⟨congrArg Prod.snd h',congrArg Prod.fst h'⟩

theorem placements (K : Type) [RCLike K] (r s : ℕ) : Placements K r s := by
  intro N M
  obtain ⟨L,i,hi,hj⟩ := fit r s N M
  refine ⟨L,i,?_⟩
  intro a b c hc v w d
  let src := Fin.append (fun j : Fin N => a.eval v j.val) (fun j : Fin M => b.eval w j.val)
  let dst := fun t : ℕ => Fin.append (fun j : Fin r => a.eval v (j.val+r*t))
    (fun j : Fin s => b.eval w (j.val+s*t))
  let out := c.eval (Fin.append v w)
  have readAt (k : Fin (N+M)) : out (i k).val = src k :=
    (hc v w (i k)).trans (i.injective.extend_apply _ _ _)
  have back (k : Fin (N+M)) (hk : src k ≠ 0) :
      ∃ (t : ℕ) (j : Fin (r+s)), (i k).val = j.val+(r+s)*t ∧ src k = dst t j := by
    cases k using Fin.addCases with
    | left k =>
      by_cases hr : r = 0
      · have hz : v = 0 := by subst r; exact Subsingleton.elim _ _
        simp [src,hz] at hk
      let j : Fin r := ⟨k.val%r,Nat.mod_lt _ (by omega)⟩
      have h : j.val+r*(k.val/r) = k.val := Nat.mod_add_div _ _
      refine ⟨k.val/r,Fin.castAdd s j,?_,?_⟩
      · simpa only [Fin.val_castAdd,h] using hi (k.val/r) j (by rw [h]; exact k.isLt)
      · simp only [src,dst,Fin.append_left,h]
    | right k =>
      by_cases hs : s = 0
      · have hz : w = 0 := by subst s; exact Subsingleton.elim _ _
        simp [src,hz] at hk
      let j : Fin s := ⟨k.val%s,Nat.mod_lt _ (by omega)⟩
      have h : j.val+s*(k.val/s) = k.val := Nat.mod_add_div _ _
      refine ⟨k.val/s,Fin.natAdd r j,?_,?_⟩
      · simpa only [Fin.val_natAdd,h] using hj (k.val/s) j (by rw [h]; exact k.isLt)
      · simp only [src,dst,Fin.append_right,h]
  funext j
  change out (j.val+(r+s)*d) = dst d j
  by_cases ho : out (j.val+(r+s)*d) = 0
  · cases j using Fin.addCases with
    | left j =>
      simp only [dst,Fin.append_left]
      by_cases h : j.val+r*d < N
      · have e := readAt (Fin.castAdd M ⟨_,h⟩)
        rw [hi d j h] at e
        exact e.trans (Fin.append_left _ _ _)
      exact ho.trans (outside a v (le_of_not_gt h)).symm
    | right j =>
      simp only [dst,Fin.append_right]
      by_cases h : j.val+s*d < M
      · have e := readAt (Fin.natAdd N ⟨_,h⟩)
        rw [hj d j h] at e
        exact e.trans (Fin.append_right _ _ _)
      exact ho.trans (outside b w (le_of_not_gt h)).symm
  have hl : j.val+(r+s)*d < L := lt_of_not_ge fun h => ho (outside c _ h)
  let l : Fin L := ⟨_,hl⟩
  obtain ⟨k,hk⟩ : ∃ k, i k = l := by
    by_contra h
    exact ho ((hc v w l).trans (Function.extend_apply' _ _ _ h))
  have hval : (i k).val = j.val+(r+s)*d := congrArg Fin.val hk
  have he := readAt k
  rw [hval] at he
  obtain ⟨t,j',h₁,h₂⟩ := back k (he ▸ ho)
  obtain ⟨rfl,rfl⟩ := index_unique (h₁.symm.trans hval)
  exact he.trans h₂

def Rename (e : Fin r ≃ Fin s) (a : Frame K r N) (b : Frame K s M) : Prop :=
  ∀ v d (i : Fin r), b.eval v ((e i).val+s*d) = a.eval (v ∘ e) (i.val+r*d)

theorem rename_ext {e : Fin r ≃ Fin s} {a : Frame K r N} {b : Frame K s M}
    {c : Frame K s L} (h : Rename e a b) (k : Rename e a c) :
    ∀ v j, b.eval v j = c.eval v j := by
  apply rows_ext
  intro v d j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact (h v d i).trans (k v d i).symm

def relabel (e : Fin r ≃ Fin s) : Std K r ≃ₗ[K] Std K s where
  toFun v := v ∘ e.symm
  invFun w := w ∘ e
  left_inv v := funext fun i => congrArg v (e.symm_apply_apply i)
  right_inv v := funext fun i => congrArg v (e.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_relabel (e : Fin r ≃ Fin s) (v w : Std K r) :
    pairing (relabel e v) (relabel e w) = pairing v w :=
  Equiv.sum_comp e.symm (fun i => star (v i) * w i)

theorem finiteRename (K : Type) [RCLike K] (e : Fin r ≃ Fin s) (N : ℕ) :
    ∃ (L : ℕ) (f : Frame K r N → Frame K s L), Continuous f ∧ ∀ a, Rename e a (f a) := by
  have hs : r = s := by simpa using Fintype.card_congr e
  subst s
  obtain ⟨p,hp⟩ : ∃ p : Equiv.Perm ℕ, ∀ d (i : Fin r), p (i.val+r*d) = (e i).val+r*d := by
    by_cases h : r = 0
    · subst r; exact ⟨1,fun _ i => Fin.elim0 i⟩
    let : NeZero r := ⟨h⟩
    let E := Nat.divModEquiv r
    refine ⟨E.trans ((Equiv.prodCongr (Equiv.refl ℕ) e).trans E.symm),?_⟩
    intro d i
    have eq : E (i.val+r*d) = (d,i) := E.eq_symm_apply.mp (by simp [E,Nat.mul_comm,Nat.add_comm])
    simp only [Equiv.trans_apply,eq,Equiv.prodCongr_apply]
    simp [E,Nat.mul_comm,Nat.add_comm]
  obtain ⟨l,hl⟩ := (Set.finite_range (fun i : Fin N => p i.val)).exists_le
  let L := l+1
  let j : Fin N ↪ Fin L := ⟨fun i => ⟨p i.val,Nat.lt_succ_of_le (hl _ ⟨i,rfl⟩)⟩,
    fun _ _ h => Fin.ext (p.injective (congrArg Fin.val h))⟩
  have hz (a : Frame K r N) (v : Std K r) (k : ℕ) (h : L ≤ k) :
      a.eval v (p.symm k) = 0 := by
    apply outside
    by_contra! hk
    have := hl _ ⟨⟨p.symm k,hk⟩,p.apply_symm_apply k⟩
    omega
  let f : Frame K r N → Frame K r L := fun a =>
    { eval := { toFun := fun v k => a.eval (v ∘ e) (p.symm k)
                map_add' := fun x y => by
                  change (a.eval ((x ∘ e) + (y ∘ e))) ∘ p.symm = _
                  rw [map_add]; rfl
                map_smul' := fun z x => by
                  change (a.eval (z • (x ∘ e))) ∘ p.symm = _
                  rw [map_smul]; rfl }
      inj := by
        intro x y h
        have he : x ∘ e = y ∘ e := a.inj (funext fun k => by
          have t : a.eval (x ∘ e) (p.symm (p k)) = a.eval (y ∘ e) (p.symm (p k)) := congrFun h (p k)
          simpa using t)
        exact e.surjective.injective_comp_right he
      orth := by
        refine ⟨L,le_rfl,fun x => hz a (x ∘ e),?_⟩
        intro x y
        refine Eq.trans ?_ ((finitePair a (x ∘ e) (y ∘ e)).trans (pair_relabel e.symm x y))
        symm
        apply Fintype.sum_of_injective j j.injective
        · intro k hk
          have h : N ≤ p.symm k.val := le_of_not_gt fun h =>
            hk ⟨⟨_,h⟩,Fin.ext (p.apply_symm_apply _)⟩
          change star (a.eval (x ∘ e) (p.symm k.val)) * _ = 0
          rw [outside a _ h]; simp
        · intro k
          change _ = star (a.eval (x ∘ e) (p.symm (p k.val))) * a.eval (y ∘ e) (p.symm (p k.val))
          rw [p.symm_apply_apply] }
  refine ⟨L,f,?_,?_⟩
  · apply continuous_induced_rng.mpr
    exact continuous_pi fun i => continuous_pi fun k =>
      (continuous_apply (p.symm k)).comp (Models.vector_cont.comp
        (continuous_id.prodMk (continuous_const (y := (Pi.single i (1 : K)) ∘ e))))
  · intro a v d i
    change a.eval (v ∘ e) (p.symm _) = _
    rw [← hp,p.symm_apply_apply]

def conjIso (e : Fin r ≃ Fin s) (g : isometryGroup K r) : isometryGroup K s :=
  ⟨((relabel e).symm.trans g.val).trans (relabel e),by
    intro v w
    exact (pair_relabel e _ _).trans ((g.property _ _).trans (pair_relabel e.symm v w))⟩

theorem rename_right {e : Fin r ≃ Fin s} {a : Frame K r N} {b : Frame K s M}
    (h : Rename e a b) (g : isometryGroup K r) :
    Rename e (right a g) (right b (conjIso e g)) := by
  intro v d i
  have eq : (conjIso e g).val v ∘ e = g.val (v ∘ e) :=
    funext fun j => congrArg (g.val (v ∘ e)) (e.symm_apply_apply j)
  exact (h ((conjIso e g).val v) d i).trans (congrArg (fun w => a.eval w _) eq)

theorem rename_frame_eq {e : Fin r ≃ Fin s} {a : Frame K r N} {b c : Frame K s M}
    (g : isometryGroup K r) (h : Rename e a b) (k : Rename e (right a g) c) :
    right b (conjIso e g) = c := by
  apply Charts.columns_injective
  exact funext fun j => funext (rename_ext (rename_right h g) k _)

theorem rename_vector {e : Fin r ≃ Fin s} {a a' : Frame K r N} {b b' : Frame K s M}
    (h : Rename e a b) (k : Rename e a' b') {v w : Std K r} (hv : a.eval v = a'.eval w) :
    b.eval (v ∘ e.symm) = b'.eval (w ∘ e.symm) := by
  by_cases hs : s = 0
  · subst s
    rw [Subsingleton.elim (v ∘ e.symm) 0,Subsingleton.elim (w ∘ e.symm) 0,map_zero,map_zero]
  funext j
  obtain ⟨i,hi⟩ := e.surjective (⟨j%s,Nat.mod_lt j (by omega)⟩ : Fin s)
  have hj : (e i).val+s*(j/s) = j := by rw [hi]; exact Nat.mod_add_div _ _
  have H := h (v ∘ e.symm) (j/s) i
  have H' := k (w ∘ e.symm) (j/s) i
  simp only [hj,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,hv] at H H'
  exact H.trans H'.symm

def Respects (T : ℕ → ℕ → Type)
    (ev : ∀ r N, Frame K r N × Std K r → T r N) : Prop :=
  ∀ {r s N M} (e : Fin r ≃ Fin s) {a a' : Frame K r N} {b b' : Frame K s M},
    Rename e a b → Rename e a' b' → ∀ v w, ev r N (a,v) = ev r N (a',w) →
      ev s M (b,v ∘ e.symm) = ev s M (b',w ∘ e.symm)

theorem standardRespects (K : Type) [RCLike K] :
    Respects (K := K) (fun r n => JointTopology.Bundles.Grass.Tautological K r ↑n)
      (fun _ _ => evaluate) := by
  intro r s N M e a a' b b' h k v w hv
  apply (Models.standard K s M).ext
  · obtain ⟨g,rfl⟩ := Charts.same_span a a' (congrArg JointTopology.Bundles.Grass.Tautological.base hv)
    rw [← rename_frame_eq g h k]
    exact (Charts.span_right _ _).symm
  · exact rename_vector h k (v := v) (w := w) (congrArg (fun z => z.vector.val) hv)

theorem soRespects : Respects (K := ℝ) SOtotal (fun _ _ => evaluateOriented) := by
  intro r s N M e a a' b b' h k v w hv
  apply (Models.oriented s M).ext
  · have eq : orientedSpan a = orientedSpan a' := congrArg OrientedTautological.base hv
    obtain ⟨g,rfl⟩ := Quotient.exact eq
    have hg : conjIso e g.val ∈ rotationGroup s := by
      change LinearEquiv.det (((relabel e).symm.trans g.val.val).trans (relabel e)) = 1
      rw [LinearEquiv.det_conj]
      exact g.property
    exact Quotient.sound ⟨⟨_,hg⟩,rename_frame_eq g.val h k⟩
  · exact rename_vector h k (v := v) (w := w) (congrArg (fun z => z.vector.val) hv)

structure Action (B : Tower K T ev) (e : Fin r ≃ Fin s) where
  act : BasedMap (B.level r) (B.level s)
  rep : ∀ {N M} {a : Frame K r N} {b : Frame K s M}, Rename e a b →
    ∀ v, act (B.rep a v) = B.rep b (v ∘ e.symm)

theorem rename_well_defined (B : Tower K T ev) (hr : Respects T ev)
    {e : Fin r ≃ Fin s} {N' M' : ℕ}
    {a : Frame K r N} {a' : Frame K r N'} {b : Frame K s M} {b' : Frame K s M'}
    {v w : Std K r} (h : Rename e a b) (k : Rename e a' b')
    (hv : B.rep a v = B.rep a' w) : B.rep b (v ∘ e.symm) = B.rep b' (w ∘ e.symm) := by
  rw [← extend_rep B (Nat.le_add_right M M') b,← extend_rep B (Nat.le_add_left M' M) b']
  exact congrArg (fun z => (B.U s).inc (M+M') (OnePoint.some z))
    (hr e (a := extend (WithTop.coe_le_coe.mpr (Nat.le_add_right N N')) a) (a' := extend (WithTop.coe_le_coe.mpr (Nat.le_add_left N' N)) a') (b := extend (WithTop.coe_le_coe.mpr (Nat.le_add_right M M')) b)
      (b' := extend (WithTop.coe_le_coe.mpr (Nat.le_add_left M' M)) b')
      (fun u d j => h u d j) (fun u d j => k u d j) _ _ (common B hv))

theorem actions (B : Tower K T ev) (hs : ∀ r N, Function.Surjective (ev r N))
    (hp : ∀ r N, IsProperMap (ev r N)) (hr : Respects T ev) (e : Fin r ≃ Fin s) :
    Nonempty (Action B e) := by
  have ex (x : B.level r) : ∃ y : B.level s, (x = B.pt r → y = B.pt s) ∧
      ∀ (n m : ℕ) (a : Frame K r n) (b : Frame K s m), Rename e a b →
        ∀ v, x = B.rep a v → y = B.rep b (v ∘ e.symm) := by
    rcases level_cases B hs x with hx|⟨n,a,v,rfl⟩
    · exact ⟨_,fun _ => rfl,fun _ _ a _ _ v h => (rep_ne B a v (h.symm.trans hx)).elim⟩
    obtain ⟨m,f,_,hf⟩ := finiteRename K e n
    exact ⟨_,fun h => (rep_ne B a v h).elim,fun _ _ _ _ h _ hv =>
      rename_well_defined B hr (hf a) h hv⟩
  choose g hg eg using ex
  refine ⟨⟨⟨⟨g,?_⟩,hg _ rfl⟩,fun {_ _ _ _} h v => eg _ _ _ _ _ h v rfl⟩⟩
  apply continuous_iff_isClosed.mpr
  intro S hS
  apply ((B.U r).finalTopology _).mpr
  intro n
  obtain ⟨m,f,cf,hf⟩ := finiteRename K e n
  let : ∀ x y, T2Space (OnePoint (T x y)) := B.haus
  let : ∀ x y, T2Space (T x y) := fun _ _ => OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (T s m) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : CompactSpace (Frame K r n) := frameCompact
  let : T2Space (Frame K s m) := frameHausdorff
  let q := (relabel (K := K) e).toContinuousLinearEquiv.toHomeomorph
  have pp : IsProperMap (Prod.map f q) := isProperMap_of_comp_of_t2
    (cf.prodMap q.continuous) continuous_snd (q.isProperMap.comp isProperMap_snd_of_compactSpace)
  obtain ⟨u,pu,hu⟩ := descendProper _ (hp r n) (hs r n) _ ((hp s m).comp pp)
    (fun z z' h => hr e (hf z.1) (hf z'.1) z.2 z'.2 h)
  have cu := OnePoint.continuous_map pu.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp pu).2)
  have eq : g ∘ (B.U r).inc n = (B.U s).inc m ∘ OnePoint.map u := by
    funext y
    induction y using OnePoint.rec with
    | infty => exact (hg _ (B.basedInc r n)).trans (B.basedInc s m).symm
    | coe z =>
      obtain ⟨⟨a,v⟩,rfl⟩ := hs r n z
      rw [Function.comp_apply,OnePoint.map_some,hu]
      exact eg _ _ _ _ _ (hf a) v rfl
  exact hS.preimage (eq.symm ▸ (((B.U s).emb m).continuous.comp cu) :
    Continuous (g ∘ (B.U r).inc n))

def row (a : Frame K r N) (d : ℕ) (v : Std K r) : Std K r :=
  fun i => a.eval v (i.val+r*d)

theorem row_sum {a : Frame K r N} {b : Frame K s M} {c : Frame K (r+s) L}
    (h : RowSum a b c) (d : ℕ) (v : Std K r) (w : Std K s) :
    row c d (Fin.append v w) = Fin.append (row a d v) (row b d w) := h v w d

theorem row_rename {e : Fin r ≃ Fin s} {a : Frame K r N} {b : Frame K s M}
    (h : Rename e a b) (d : ℕ) (v : Std K s) :
    row b d v ∘ e = row a d (v ∘ e) := funext (h v d)

omit [RCLike K] in
theorem app_flip (v : Std K r) (w : Std K s) :
    Fin.append w v ∘ finAddFlip = Fin.append v w := by
  funext i
  cases i using Fin.addCases <;> simp

omit [RCLike K] in
theorem app_sum {t u : ℕ} (e : Fin r ≃ Fin t) (f : Fin s ≃ Fin u)
    (v : Std K t) (w : Std K u) :
    Fin.append v w ∘ ThomRingSpec.sum e f = Fin.append (v ∘ e) (w ∘ f) := by
  funext i
  cases i using Fin.addCases <;> simp [ThomRingSpec.sum]

theorem row_natural {t u P Q D : ℕ} {e : Fin r ≃ Fin t} {f : Fin s ≃ Fin u}
    {a : Frame K r N} {b : Frame K s M} {c : Frame K (r+s) L}
    {a' : Frame K t P} {b' : Frame K u Q} {c' : Frame K (t+u) D}
    (h : RowSum a b c) (h' : RowSum a' b' c') (ha : Rename e a a') (hb : Rename f b b') :
    Rename (ThomRingSpec.sum e f) c c' := by
  intro v d
  change ∀ i, (row c' d v ∘ ThomRingSpec.sum e f) i = row c d (v ∘ ThomRingSpec.sum e f) i
  obtain ⟨⟨x,y⟩,rfl⟩ := (appendEquiv (K := K) (r := t) (s := u)).surjective v
  change ∀ i, (row c' d (Fin.append x y) ∘ ThomRingSpec.sum e f) i =
    row c d (Fin.append x y ∘ ThomRingSpec.sum e f) i
  rw [row_sum h',app_sum,app_sum,row_rename ha,row_rename hb,row_sum h]
  exact fun _ => rfl

theorem row_flip {P : ℕ} {a : Frame K r N} {b : Frame K s M}
    {c : Frame K (r+s) L} {c' : Frame K (s+r) P}
    (h : RowSum a b c) (k : RowSum b a c') : Rename finAddFlip c c' := by
  intro v d
  obtain ⟨⟨x,y⟩,rfl⟩ := (appendEquiv (K := K) (r := s) (s := r)).surjective v
  change ∀ i, (row c' d (Fin.append x y) ∘ finAddFlip) i = row c d (Fin.append x y ∘ finAddFlip) i
  rw [row_sum k,app_flip,app_flip,row_sum h]
  exact fun _ => rfl

omit [RCLike K] in
theorem app_assoc {t : ℕ} (x : Std K r) (y : Std K s) (z : Std K t) :
    Fin.append x (Fin.append y z) ∘ finCongr (Nat.add_assoc r s t) =
    Fin.append (Fin.append x y) z := (Fin.append_assoc x y z).symm

theorem row_assoc {t P Q D E : ℕ} {a : Frame K r N} {b : Frame K s M} {c : Frame K t L}
    {ab : Frame K (r+s) P} {bc : Frame K (s+t) Q}
    {l : Frame K (r+s+t) D} {k : Frame K (r+(s+t)) E}
    (h₁ : RowSum a b ab) (h₂ : RowSum b c bc) (h₃ : RowSum ab c l) (h₄ : RowSum a bc k) :
    Rename (finCongr (Nat.add_assoc r s t)) l k := by
  intro v d
  obtain ⟨⟨x,w⟩,rfl⟩ := (appendEquiv (K := K) (r := r) (s := s+t)).surjective v
  obtain ⟨⟨y,z⟩,rfl⟩ := (appendEquiv (K := K) (r := s) (s := t)).surjective w
  let e := finCongr (Nat.add_assoc r s t)
  change ∀ i, (row k d (Fin.append x (Fin.append y z)) ∘ e) i =
    row l d (Fin.append x (Fin.append y z) ∘ e) i
  unfold e
  rw [row_sum h₄,row_sum h₂,app_assoc,app_assoc,row_sum h₃,row_sum h₁]
  exact fun _ => rfl

theorem row_first (v : Std K r) (d : ℕ) : row (first K r) d v = if d = 0 then v else 0 := by
  split
  · subst d
    funext i
    simpa [row] using first_eval v i
  · funext i
    exact outside _ _ (le_trans (Nat.le_mul_of_pos_right r (by omega)) (Nat.le_add_left _ _))

theorem first_pair (K : Type) [RCLike K] (r s : ℕ) :
    RowSum (first K r) (first K s) (first K (r+s)) := by
  intro v w d
  change row _ _ _ = Fin.append (row _ _ _) (row _ _ _)
  rw [row_first,row_first,row_first]
  split
  · rfl
  · funext i
    cases i using Fin.addCases <;> simp

theorem first_rename (K : Type) [RCLike K] (e : Fin r ≃ Fin s) :
    Rename e (first K r) (first K s) := by
  intro v d i
  change row (first K s) d v (e i) = row (first K r) d (v ∘ e) i
  rw [row_first,row_first]
  split <;> rfl

theorem app_zero (x : Std K r) :
    x ∘ finCongr (Nat.zero_add r) = Fin.append (0 : Std K 0) x :=
  (Fin.append_left_nil _ _ rfl).symm

theorem row_zero {a : Frame K r N} {b : Frame K (0+r) M} (h : RowSum (first K 0) a b) :
    Rename (finCongr (Nat.zero_add r)) b a := by
  intro v d
  change ∀ i, (row a d v ∘ finCongr (Nat.zero_add r)) i =
    row b d (v ∘ finCongr (Nat.zero_add r)) i
  rw [app_zero,app_zero,row_sum h,Subsingleton.elim (row (first K 0) d 0) 0]
  exact fun _ => rfl

theorem Product.pair (p : Product A r s) (a : Frame K r N) (b : Frame K s M) :
    ∃ (l : ℕ) (c : Frame K (r+s) l), RowSum a b c ∧
      ∀ v w, p.mul (A.rep a v) (A.rep b w) = A.rep c (Fin.append v w) := by
  obtain ⟨l,i,hi⟩ := placements K r s N M
  have h := hi a b _ (blockFrame_spec i a b)
  exact ⟨_,_,h,p.rep h⟩

theorem Action.on (e : Fin r ≃ Fin s) (p : Action A e)
    {a : Frame K r N} {b : Frame K s M} (h : Rename e a b)
    {v : Std K r} {w : Std K s} (he : w ∘ e = v) : p.act (A.rep a v) = A.rep b w := by
  subst v
  rw [p.rep h,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

theorem Action.base {e : Fin r ≃ Fin s} (p : Action A e) :
    p.act (A.pt r) = A.pt s := p.act.point_eq

set_option maxHeartbeats 1200000 in
theorem build (B : Tower K T ev) (hs : ∀ r N, Function.Surjective (ev r N))
    (hp : ∀ r N, IsProperMap (ev r N)) (hr : Respects T ev) (hb : B.blocks) :
    Nonempty (ThomRingSpec.Ring B) := by
  let P (r s : ℕ) := (products B hs hb (placements K r s)).some
  let D {r s : ℕ} (e : Fin r ≃ Fin s) := (actions B hs hp hr e).some
  choose u hu using unitMaps B hp
  refine ⟨{
    act := fun e => (D e).act
    id := ?_
    comp := ?_
    mul := fun r s => (P r s).mul
    cont := fun r s => (P r s).cont
    left := fun r s => (P r s).left
    right := fun r s => (P r s).right
    natural := ?_
    assoc := ?_
    symm := ?_
    η := u
    equivariant := ?_
    add := ?_
    one := ?_
    standard := fun r => ⟨first K r,first_eval,hu r⟩
    product := ?_ }⟩
  · intro r x
    rcases level_cases B hs x with hx|⟨n,a,v,rfl⟩
    · rw [hx,Action.base]
    exact Action.on _ _ (a := a) (b := a) (fun _ _ _ => rfl) rfl
  · intro r s t e f x
    rcases level_cases B hs x with hx|⟨n,a,v,rfl⟩
    · rw [hx,Action.base,Action.base,Action.base]
    obtain ⟨m,g,_,hg⟩ := finiteRename K e n
    obtain ⟨l,k,_,hk⟩ := finiteRename K f m
    have hh : Rename (e.trans f) a (k (g a)) := fun w d i =>
      (hk (g a) w d (e i)).trans (hg a (w ∘ f) d i)
    rw [Action.rep _ (hg a),Action.rep _ (hk (g a)),Action.rep _ hh]
    rfl
  · intro r s t q e f x y
    rcases level_cases B hs x with hx|⟨n,a,v,rfl⟩
    · rw [hx,Product.left,Action.base,Action.base,Product.left]
    rcases level_cases B hs y with hy|⟨m,b,w,rfl⟩
    · rw [hy,Product.right,Action.base,Action.base,Product.right]
    obtain ⟨l,g,_,hg⟩ := finiteRename K e n
    obtain ⟨j,k,_,hk⟩ := finiteRename K f m
    obtain ⟨_,c,hc,ec⟩ := (P r s).pair a b
    obtain ⟨_,c',hc',ec'⟩ := (P t q).pair (g a) (k b)
    rw [ec,Action.rep _ (hg a),Action.rep _ (hk b),ec']
    apply Action.on _ _ (row_natural hc hc' (hg a) (hk b))
    rw [app_sum]
    simp [Function.comp_def]
  · intro r s t x y z
    rcases level_cases B hs x with hx|⟨n,a,v,rfl⟩
    · rw [hx,Product.left,Product.left,Action.base,Product.left]
    rcases level_cases B hs y with hy|⟨m,b,w,rfl⟩
    · rw [hy,Product.right,Product.left,Action.base,Product.left,Product.right]
    rcases level_cases B hs z with hz|⟨l,c,j,rfl⟩
    · rw [hz,Product.right,Action.base,Product.right,Product.right]
    obtain ⟨_,ab,h₁,e₁⟩ := (P r s).pair a b
    obtain ⟨_,bc,h₂,e₂⟩ := (P s t).pair b c
    obtain ⟨_,_,h₃,e₃⟩ := (P (r+s) t).pair ab c
    obtain ⟨_,_,h₄,e₄⟩ := (P r (s+t)).pair a bc
    rw [e₁,e₂,e₃,e₄]
    exact Action.on _ _ (row_assoc h₁ h₂ h₃ h₄) (app_assoc v w j)
  · intro r s x y
    rcases level_cases B hs x with hx|⟨n,a,v,rfl⟩
    · rw [hx,Product.left,Action.base,Product.right]
    rcases level_cases B hs y with hy|⟨m,b,w,rfl⟩
    · rw [hy,Product.right,Action.base,Product.left]
    obtain ⟨_,_,h₁,e₁⟩ := (P r s).pair a b
    obtain ⟨_,_,h₂,e₂⟩ := (P s r).pair b a
    rw [e₁,e₂]
    exact Action.on _ _ (row_flip h₁ h₂) (app_flip v w)
  · intro r s e v
    rw [hu,hu,Action.rep _ (first_rename K e)]
  · intro r s v w
    rw [hu,hu,hu,Product.rep _ (first_pair K r s)]
  · intro r x
    rcases level_cases B hs x with hx|⟨n,a,v,rfl⟩
    · rw [hx,Product.right,Action.base]
    obtain ⟨_,_,h₁,e₁⟩ := (P 0 r).pair (first K 0) a
    rw [hu,e₁]
    exact Action.on _ _ (row_zero h₁) (app_zero v)
  · intro r s n m
    obtain ⟨l,i,hi⟩ := placements K r s n m
    exact ⟨l,i,fun a b => ⟨_,blockFrame_spec i a b,
      (P r s).rep (hi _ _ _ (blockFrame_spec i a b))⟩⟩

section Ordinary
open JointTopology.Bundles ThomLevels.CellAssembly

theorem realTower : Nonempty Otower := by
  apply buildAll
  intro r
  let M := Grassmann.Tower.models ℝ r
  let := M.cw
  let ht (n : ℕ) : T2Space (OnePoint (Ototal r n)) := by
    have : T2Space (Plane ℝ r ↑n) := by
      cases r with
      | zero =>
        let := ((Schubert.start ℝ).1 (↑n)).some
        infer_instance
      | succ k => exact (Charts.planesT2 ℝ _ (Nat.succ_pos k)).1 n
    exact evaluationHaus (Models.standard ℝ r n) Charts.span_surjective ⟨rfl⟩
  have stages (n : ℕ) : ∃ D : BaseStage (Plane ℝ r ⊤) (Models.standard ℝ r n),
      D.j = extendPlane le_top := by
    obtain ⟨S,hS,_,he,_⟩ := M.stages n
    exact ⟨⟨Charts.span_surjective,extendPlane le_top,he,S,hS,
      fun _ b => Schubert.disk_frame b⟩,rfl⟩
  choose D hd using stages
  apply buildRank (fun n => Models.standard ℝ r n) D
  intro n a
  rw [hd,hd]
  rfl

theorem ordinaryModel : ordinary := by
  obtain ⟨B⟩ := realTower
  have hs (r n) := evaluationSurj (Models.standard ℝ r n) Charts.span_surjective
  have hp (r n) := properEvaluation (Models.standard ℝ r n) (B.haus r n)
  have hb : B.blocks := by
    apply B.blocks_of_eval hp hs
    intro r s N M L c a a' b b' v v' w w' ha hb
    apply (Models.standard ℝ (r+s) L).ext
    · exact actBlock_span c (congrArg Grass.Tautological.base ha) (congrArg Grass.Tautological.base hb)
    · have e : a.eval v = a'.eval v' := congrArg (fun z => z.vector.val) ha
      have f : b.eval w = b'.eval w' := congrArg (fun z => z.vector.val) hb
      change (actBlock c a b).eval (Fin.append v w) = (actBlock c a' b').eval (Fin.append v' w')
      rw [actBlock_eval,actBlock_eval,e,f]
  obtain ⟨R⟩ := build B hs hp (standardRespects ℝ) hb
  choose d hd using realStructure R
  exact ⟨B,R,d,B.reduction,hb,compareShift R hb (hp 1 1),hd⟩
end Ordinary

theorem extend_flip (i : Fin (M+N) ↪ Fin L) (x : Std K N) (y : Std K M) (j : Fin L) :
    Function.extend (finAddFlip.toEmbedding.trans i) (Fin.append x y) 0 j =
    Function.extend i (Fin.append y x) 0 j := by
  by_cases h : ∃ k, i k = j
  · obtain ⟨k,rfl⟩ := h
    obtain ⟨l,rfl⟩ := (finAddFlip (m := N) (n := M)).surjective k
    rw [i.injective.extend_apply]
    exact ((finAddFlip.toEmbedding.trans i).injective.extend_apply _ _ l).trans
      (congrFun (app_flip x y).symm l)
  have h' : ¬ ∃ k, (finAddFlip.toEmbedding.trans i) k = j :=
    fun ⟨k,hk⟩ => h ⟨finAddFlip k,hk⟩
  rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h']

theorem joined_flip {a : Frame K r N} {b : Frame K s M} {i : Fin (M+N) ↪ Fin L}
    {c : Frame K (r+s) L} {d : Frame K (s+r) L}
    (h : joined (finAddFlip.toEmbedding.trans i) a b c) (k : joined i b a d)
    (v : Std K r) (w : Std K s) :
    c.eval (Fin.append v w) = d.eval (Fin.append w v) := by
  funext j
  by_cases hj : j < L
  · exact (h v w ⟨j,hj⟩).trans ((extend_flip i _ _ ⟨j,hj⟩).trans (k w v ⟨j,hj⟩).symm)
  rw [outside c _ (by omega),outside d _ (by omega)]

theorem equalComplex {B : Utower} {a b : Frame ℂ r N}
    (e : LinearMap.range a.eval = LinearMap.range b.eval)
    {v w : Std ℂ r} (h : a.eval v = b.eval w) : B.rep a v = B.rep b w := by
  apply congrArg (fun z => (B.U r).inc N (OnePoint.some z))
  apply (Models.standard ℂ r N).ext
  · change spanMap a = spanMap b
    simpa only [spanMap,Plane.mk.injEq] using e
  · exact h

theorem swapped {B : Utower} (R : ThomRingSpec.Ring B)
    {a : Frame ℂ r N} {b : Frame ℂ s M} {i : Fin (M+N) ↪ Fin L}
    {c : Frame ℂ (r+s) L} {d : Frame ℂ (s+r) L}
    (h : joined (finAddFlip.toEmbedding.trans i) a b c) (k : joined i b a d)
    (v : Std ℂ r) (w : Std ℂ s) :
    B.rep c (Fin.append v w) = R.act (finCongr (Nat.add_comm s r)) (B.rep d (Fin.append w v)) := by
  obtain ⟨d',hd,ed⟩ := act_frame R (Nat.add_comm s r) d
  let E := finCongr (Nat.add_comm s r)
  have eq (x : Std ℂ r) (y : Std ℂ s) :
      c.eval (Fin.append x y) = d'.eval (Fin.append y x ∘ E.symm) := by
    rw [hd]
    change _ = d.eval ((Fin.append y x ∘ E.symm) ∘ E)
    rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    exact joined_flip h k x y
  rw [ed]
  apply equalComplex _ (eq v w)
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := (appendEquiv (K := ℂ) (r := r) (s := s)).surjective u
    exact ⟨_,(eq x y).symm⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨⟨y,x⟩,he⟩ := (appendEquiv (K := ℂ) (r := s) (s := r)).surjective (u ∘ E)
    change Fin.append y x = u ∘ E at he
    refine ⟨Fin.append x y,(eq x y).trans ?_⟩
    rw [he,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

theorem swapProof {B : Utower} (R : ThomRingSpec.Ring B) : swapHomotopy R := by
  intro r s N M X
  obtain ⟨L,i,hi⟩ := R.product r s N M
  obtain ⟨D,j,hj⟩ := R.product s r M N
  obtain ⟨F,hF,H⟩ := uBlocks B r s N M
  let k := finAddFlip.toEmbedding.trans j
  refine ⟨F L i,F D k,H _ _ _ _,?_⟩
  intro a b v w x
  obtain ⟨c,hc,ec⟩ := hF L i a b
  obtain ⟨d,hd,ed⟩ := hi a b
  obtain ⟨p,hp,ep⟩ := hF D k a b
  obtain ⟨q,hq,eq⟩ := hj b a
  constructor
  · refine (ec v w).trans (Eq.trans ?_ (ed v w).symm)
    apply same_rep
    intro u l
    obtain ⟨⟨v',w'⟩,rfl⟩ := (appendEquiv (K := ℂ) (r := r) (s := s)).surjective u
    by_cases h : l < L
    · exact (hc v' w' ⟨l,h⟩).trans (hd v' w' ⟨l,h⟩).symm
    rw [outside c _ (by omega),outside d _ (by omega)]
  · rw [eq]
    exact (ep v w).trans (swapped R hp hq v w)

theorem complexOfRing {B : Utower} (R : ThomRingSpec.Ring B) : complex := by
  choose d hd using complexStructure R
  obtain ⟨E,hE⟩ := interpolationTheorem B.level B.cg d
  exact ⟨B,R,d,E,B.reduction,uBlocks B,compareShift R (uBlocks B)
    (properEvaluation (Models.standard ℂ 1 1) (complexTotalHaus 1 1)),swapProof R,hE,hd⟩

theorem assemble (so : ∀ B : SOtower, Nonempty (ThomRingSpec.Ring B))
    (mu : ∀ B : Utower, Nonempty (ThomRingSpec.Ring B)) : ThomRingSpec.result := by
  obtain ⟨B,_⟩ := orientedModelTheorem
  obtain ⟨C,_⟩ := complexModelTheorem
  exact ⟨realModelTheorem,ordinaryModel,orientedOfRing (so B).some,complexOfRing (mu C).some,
    evenComparisonTheorem,signs⟩

theorem result : ThomRingSpec.result := by
  apply assemble
  · intro B
    exact build B (fun r n => evaluationSurj (Models.oriented r n) Charts.oriented_surjective)
      (fun r n => properEvaluation (Models.oriented r n) (B.haus r n)) soRespects (soBlocks B)
  · intro B
    exact build B (fun r n => evaluationSurj (Models.standard ℂ r n) Charts.span_surjective)
      (fun r n => properEvaluation (Models.standard ℂ r n) (B.haus r n)) (standardRespects ℂ) (uBlocks B)

end IndexGeometry.TOP05.ThomRing
