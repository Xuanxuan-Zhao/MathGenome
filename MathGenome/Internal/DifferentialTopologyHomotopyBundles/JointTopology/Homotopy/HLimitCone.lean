import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLimitCone

namespace JointTopology.HLimitCone
universe u v

private theorem thread {E : ℕ → Type*} (P : ∀ n, E n → Prop)
    (r : ∀ n, E (n+1) → E n) (start : ∃ a, P 0 a)
    (step : ∀ n a, P n a → ∃ b, P (n+1) b ∧ r n b = a) :
    ∃ a : ∀ n, E n, (∀ n, P n (a n)) ∧ ∀ n, r n (a (n+1)) = a n := by
  let S := fun n => {a // P n a}
  let nextP (n) (a : S n) := step n a.val a.property
  let lift (n) (a : S n) : S (n+1) :=
    ⟨(nextP n a).choose, (nextP n a).choose_spec.1⟩
  let seq : ∀ n, S n := Nat.rec (motive := S) ⟨start.choose, start.choose_spec⟩ lift
  exact ⟨fun n => (seq n).val, fun n => (seq n).property,
    fun n => (nextP n (seq n)).choose_spec.2⟩

theorem acyclic_limit : LimitStatement.{u} := by
  intro T onto base ker i x hx
  have closed (n) : (T.C n).d (i+1) (x.val n) = 0 :=
    congrArg (fun z : T.limit.V (i+1+1) => z.val n) hx
  let P := fun n (a : (T.C n).V i) => (T.C n).d i a = x.val n
  have step : ∀ n a, P n a → ∃ b, P (n+1) b ∧ (T.r n).f i b = a := by
    intro n a ha
    obtain ⟨b,hb⟩ := onto n i a
    let z : (T.kernel n).V (i+1) :=
      ⟨x.val (n+1) - (T.C (n+1)).d i b, by
        rw [LinearMap.mem_ker, map_sub, x.property n, (T.r n).comm, hb, ha, sub_self]⟩
    have hz : (T.kernel n).d (i+1) z = 0 := by
      apply Subtype.ext
      change (T.C (n+1)).d (i+1) (x.val (n+1) - (T.C (n+1)).d i b) = 0
      rw [map_sub, closed, Cochains.dd, sub_self]
    obtain ⟨c,hc⟩ := ker n i z hz
    have eq : (T.C (n+1)).d i c.val = x.val (n+1) - (T.C (n+1)).d i b :=
      congrArg Subtype.val hc
    refine ⟨c.val + b, ?_, ?_⟩
    · unfold P
      rw [map_add, eq, sub_add_cancel]
    · rw [map_add, LinearMap.mem_ker.mp c.property, zero_add, hb]
  obtain ⟨a,ha,hr⟩ := thread P (fun n => (T.r n).f i) (base i _ (closed 0)) step
  exact ⟨⟨a,hr⟩, Subtype.ext (funext ha)⟩

variable {A : Cochains.{u}} {B : Cochains.{v}} {F : Map A B}

theorem cone_of_quasi (h : Quasi F) : ConeAcyclic F := by
  intro i x y hx hy
  obtain ⟨a,ha⟩ := h.1 (i+1) x hx ⟨y, hy.symm⟩
  have hz : B.d (i+1) (y - F.f (i+1) a) = 0 := by
    rw [map_sub, ← F.comm, ha, hy, sub_self]
  obtain ⟨z,b,hz',hb⟩ := h.2 i _ hz
  refine ⟨z+a,b, by rw [map_add,hz',zero_add,ha], ?_⟩
  rw [map_add, add_sub_right_comm, hb, sub_add_cancel]

theorem quasi_of_cone (h : ConeAcyclic F) : Quasi F := by
  constructor
  · intro i
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, (sub_add_cancel i 1).symm⟩
    rintro x hx ⟨y,hy⟩
    obtain ⟨a,_,ha,_⟩ := h j x y hx hy.symm
    exact ⟨a,ha⟩
  · intro i y hy
    exact h i 0 y (map_zero _) (by rw [map_zero, hy])

private theorem cone_step {T : Tower.{u}} {U : Tower.{v}} (G : TowerMap T U)
    (ht : T.Onto) (hu : U.Onto) (n : ℕ) (hk : ConeAcyclic (G.onKernel n))
    (i : ℤ) (x : (T.C (n+1)).V (i+1+1)) (y : (U.C (n+1)).V (i+1))
    (hx : (T.C (n+1)).d (i+1+1) x = 0)
    (hy : (G.atLevel (n+1)).f (i+1+1) x = (U.C (n+1)).d (i+1) y)
    (a : (T.C n).V (i+1)) (b : (U.C n).V i)
    (ha : (T.C n).d (i+1) a = (T.r n).f (i+1+1) x)
    (hb : (G.atLevel n).f (i+1) a - (U.C n).d i b = (U.r n).f (i+1) y) :
    ∃ c e, (T.C (n+1)).d (i+1) c = x ∧
      (G.atLevel (n+1)).f (i+1) c - (U.C (n+1)).d i e = y ∧
      (T.r n).f (i+1) c = a ∧ (U.r n).f i e = b := by
  obtain ⟨p,hp⟩ := ht n (i+1) a
  obtain ⟨q,hq⟩ := hu n i b
  let z : (T.kernel n).V (i+1+1) :=
    ⟨x - (T.C (n+1)).d (i+1) p, by
      rw [LinearMap.mem_ker, map_sub, (T.r n).comm, hp, ha, sub_self]⟩
  let w : (U.kernel n).V (i+1) :=
    ⟨y - ((G.atLevel (n+1)).f (i+1) p - (U.C (n+1)).d i q), by
      rw [LinearMap.mem_ker, map_sub, map_sub, G.square, (U.r n).comm, hp, hq, hb, sub_self]⟩
  have hz : (T.kernel n).d (i+1+1) z = 0 := by
    apply Subtype.ext
    change (T.C (n+1)).d (i+1+1) (x - (T.C (n+1)).d (i+1) p) = 0
    rw [map_sub, hx, Cochains.dd, sub_self]
  have hw : (G.onKernel n).f (i+1+1) z = (U.kernel n).d (i+1) w := by
    apply Subtype.ext
    change (G.atLevel (n+1)).f (i+1+1) (x - (T.C (n+1)).d (i+1) p) =
      (U.C (n+1)).d (i+1) (y - ((G.atLevel (n+1)).f (i+1) p - (U.C (n+1)).d i q))
    rw [map_sub, map_sub, map_sub, hy, Map.comm, Cochains.dd, sub_zero]
  obtain ⟨s,t,hs,ht'⟩ := hk i z w hz hw
  have ds : (T.C (n+1)).d (i+1) s.val = x - (T.C (n+1)).d (i+1) p :=
    congrArg Subtype.val hs
  have dt : (G.atLevel (n+1)).f (i+1) s.val - (U.C (n+1)).d i t.val =
      y - ((G.atLevel (n+1)).f (i+1) p - (U.C (n+1)).d i q) :=
    congrArg Subtype.val ht'
  refine ⟨s.val+p,t.val+q,?_,?_,?_,?_⟩
  · rw [map_add, ds, sub_add_cancel]
  · rw [map_add, map_add, add_sub_add_comm, dt, sub_add_cancel]
  · rw [map_add, LinearMap.mem_ker.mp s.property, zero_add, hp]
  · rw [map_add, LinearMap.mem_ker.mp t.property, zero_add, hq]

theorem comparison_limit : ComparisonStatement.{u,v} := by
  intro T U G ht hu base ker
  suffices H : ConeAcyclic G.onLimit from ⟨H, quasi_of_cone H⟩
  intro i x y hx hy
  have closed (n) : (T.C n).d (i+1+1) (x.val n) = 0 :=
    congrArg (fun z : T.limit.V (i+1+1+1) => z.val n) hx
  have rel (n) : (G.atLevel n).f (i+1+1) (x.val n) = (U.C n).d (i+1) (y.val n) :=
    congrArg (fun z : U.limit.V (i+1+1) => z.val n) hy
  let E := fun n => (T.C n).V (i+1) × (U.C n).V i
  let P := fun n (p : E n) => (T.C n).d (i+1) p.1 = x.val n ∧
    (G.atLevel n).f (i+1) p.1 - (U.C n).d i p.2 = y.val n
  let r := fun n (p : E (n+1)) => ((T.r n).f (i+1) p.1, (U.r n).f i p.2)
  have start : ∃ p, P 0 p := by
    obtain ⟨a,b,h⟩ := cone_of_quasi base i _ _ (closed 0) (rel 0)
    exact ⟨(a,b),h⟩
  have step : ∀ n p, P n p → ∃ q, P (n+1) q ∧ r n q = p := by
    rintro n ⟨a,b⟩ ⟨ha,hb⟩
    obtain ⟨c,e,hc,he,rc,re⟩ := cone_step G ht hu n (cone_of_quasi (ker n)) i
      _ _ (closed (n+1)) (rel (n+1)) a b (ha.trans (x.property n).symm)
        (hb.trans (y.property n).symm)
    exact ⟨(c,e),⟨hc,he⟩, Prod.ext rc re⟩
  obtain ⟨p,hp,hr⟩ := thread P r start step
  refine ⟨⟨fun n => (p n).1, fun n => congrArg Prod.fst (hr n)⟩,
    ⟨fun n => (p n).2, fun n => congrArg Prod.snd (hr n)⟩, ?_, ?_⟩
  · exact Subtype.ext (funext fun n => (hp n).1)
  · exact Subtype.ext (funext fun n => (hp n).2)

end JointTopology.HLimitCone
