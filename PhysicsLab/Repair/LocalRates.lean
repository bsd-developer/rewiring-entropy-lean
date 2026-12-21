import PhysicsLab.Repair.Views
import PhysicsLab.Repair.Decode

/-! Rates on the same crossing in two opposite journeys.
    The comparison uses marked pre-edit views, including for reverse moves. -/

namespace PhysicsLab.Repair

open SimpleGraph

variable {V C : Type*} [Fintype V] {D R L : ℕ} {X : Network V C D}
  {q : Move V C D → ℝ} {hq : ∀ e, 0 < q e}

/-- The rate is on a directed pair of states. Any pair of compatible
    exchange witnesses with isomorphic marked pre-edit views suffices.
    The order of the path in a witness gives no separate rate. -/
def ExchangeLocal (R : ℕ) (q : Move V C D → ℝ) : Prop :=
  ∀ (e d : Move V C D) (l b r t : V) (p : V → V),
    Exchange e.val.1.val.1 e.val.2.val.1 l b r t →
    Exchange d.val.1.val.1 d.val.2.val.1 (p l) (p b) (p r) (p t) →
    ViewMap e.val.1.val.1 d.val.1.val.1 e.val.1.val.2 d.val.1.val.2
      (insert b {l,r,t}) (insert (p b) {p l,p r,p t}) R p →
    q e = q d

/-- Two journeys follow one original shortest path from opposite endpoints.
    Their initial marked balls have the same coloured type. -/
structure Opposite (R : ℕ) (s t : Journey q hq) : Prop where
  input : t.start = s.start
  length : t.L = s.L
  dest : s.w s.L = t.b
  origin : t.w t.L = s.b
  shortest : s.start.val.1.dist s.b t.b = s.L
  mirror : ∀ j, 0 < j → j < s.L → t.w (s.L-j) = s.w j
  ends : ∃ f g,
    EndMap s.start.val.1 s.start.val.2 R s.b s.a (s.w 0) (s.w 1)
      t.b t.a (t.w 0) (t.w 1) f g ∧
    EndMap s.start.val.1 s.start.val.2 R t.b t.a (t.w 0) (t.w 1)
      s.b s.a (s.w 0) (s.w 1) g f

omit [Fintype V] in
private lemma flipped {G F : SimpleGraph V} {x b y z : V} (h : Exchange G F x b y z) :
    Exchange F G z b y x := by
  obtain ⟨nd,hg,hf,hc⟩ := h
  refine ⟨?_,hf,hg,?_,?_⟩
  · simp at nd ⊢
    grind
  · rw [Set.pair_comm (s(z,b)),Set.pair_comm (s(z,y))]
    exact hc.2
  · rw [Set.pair_comm (s(z,y)),Set.pair_comm (s(z,b))]
    exact hc.1

private lemma rates_at_edge {b a c d : V} {w v : ℕ → V} {j k : ℕ} {f g : V → V}
    {e e' : Move V C D} (loc : ExchangeLocal R q)
    (s : Rail X.val.1 b a w L) (t : Rail X.val.1 c d v L)
    (hj : j+2 ≤ L) (hk : k+2 ≤ L)
    (left : RailStep X b w j e) (right : RailStep X c v k e')
    (m : EndMap X.val.1 X.val.2 R b a (w 0) (w 1) c d (v 0) (v 1) f g)
    (m' : EndMap X.val.1 X.val.2 R c d (v 0) (v 1) b a (w 0) (w 1) g f)
    (z : v k = w (j+2)) (y : v (k+1) = w (j+1)) (x : v (k+2) = w j)
    (far : ∀ u ∈ ({w j,w (j+1),w (j+2)} : Set V), farFrom X.val.1 b c (2*R+3) u) :
    q e = q (reverseMove e') ∧ q (reverseMove e) = q e' := by
  obtain ⟨lc,lb,le,la⟩ := left
  obtain ⟨rc,rb,re,ra⟩ := right
  have lc' := e.property.1.symm.trans lc
  have rc' := e'.property.1.symm.trans rc
  have A : w j ∈ ({w j,w (j+1),w (j+2)} : Set V) := by simp
  have B : w (j+1) ∈ ({w j,w (j+1),w (j+2)} : Set V) := by simp
  have C' : w (j+2) ∈ ({w j,w (j+1),w (j+2)} : Set V) := by simp
  obtain ⟨p,pb,fix,view⟩ := transport_views X.property.1 s t (j := j) (k := k+1)
    (by omega) hk lb ra y x A B far m m'
  obtain ⟨r,rb',fix',view'⟩ := transport_views X.property.1 s t (j := j+1) (k := k)
    hj (by omega) la rb z y B C' far m m'
  rw [z,y,x] at re
  constructor
  · apply loc e (reverseMove e') _ _ _ _ p le
    · rw [fix _ A,pb,fix _ B,fix _ C']
      exact flipped re
    · change ViewMap _ e'.val.2.val.1 _ e'.val.2.val.2 _ _ _ _
      rw [fix _ A,pb,fix _ B,fix _ C',lc,rc']
      exact view
  · apply loc (reverseMove e) e' _ _ _ _ r (flipped le)
    · rw [fix' _ A,rb',fix' _ B,fix' _ C']
      exact re
    · change ViewMap e.val.2.val.1 _ e.val.2.val.2 _ _ _ _ _
      rw [fix' _ A,rb',fix' _ B,fix' _ C',lc',rc]
      have order : ({w (j+2),w (j+1),w j} : Set V) = {w j,w (j+1),w (j+2)} := by
        ext u
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        tauto
      rw [order]
      exact view'

omit [Fintype V] in
private lemma along {G : SimpleGraph V} {w : ℕ → V} {a b : V}
    (conn : G.Connected) (h : Rail G b a w L) (i : ℕ) (hi : 0 < i) (hi' : i ≤ L) :
    G.dist b (w i) ≤ i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases iz : i = 0
    · subst i
      exact (dist_eq_one_iff_adj.mpr ((h.center _).mpr (.inr (.inr rfl)))).le
    have edge := h.links i (by omega) hi'
    have tri := conn.dist_triangle (u := b) (v := w i) (w := w (i+1))
    rw [dist_eq_one_iff_adj.mpr edge] at tri
    exact tri.trans (Nat.add_le_add_right (ih (by omega) (by omega)) 1)

private lemma central_distance (s t : Journey q hq) (op : Opposite R s t)
    (i : ℕ) (hi : 0 < i) (hi' : i < s.L) :
    s.start.val.1.dist s.b (s.w i) = i ∧
    s.start.val.1.dist t.b (s.w i) = s.L-i := by
  have hl := along s.start.property.1 s.rail i hi hi'.le
  have rt := t.rail
  rw [op.input,op.length] at rt
  have hr := along s.start.property.1 rt (s.L-i) (by omega) (by omega)
  rw [op.mirror i hi hi'] at hr
  have tri := s.start.property.1.dist_triangle (u := s.b) (v := s.w i) (w := t.b)
  rw [op.shortest,SimpleGraph.dist_comm (u := s.w i) (v := t.b)] at tri
  omega

/-- F3 paired crossings in the actual lists of moves. Index i denotes
    the vertex passed, numbered from 1 in the left journey. The right
    journey passes it in the opposite direction at vertex number L-i.
    Only local invariance of the summed rate per move is assumed. -/
theorem central_rates (loc : ExchangeLocal R q) (s t : Journey q hq) (op : Opposite R s t)
    (i : ℕ) (hi : 5*R+20 < i) (hi' : 5*R+20 < s.L-i) :
    ∃ e e' : Move V C D, s.path[i-1]? = some e ∧ t.path[s.L-i-1]? = some e' ∧
      q e = q (reverseMove e') ∧ q (reverseMove e) = q e' ∧
      (q e / q (reverseMove e)) * (q e' / q (reverseMove e')) = 1 := by
  let j := i-1
  let k := s.L-i-1
  have length := op.length
  have he : j+1 = i := by unfold j; omega
  have hsum : k+i+1 = s.L := by unfold k; omega
  have z : t.w k = s.w (j+2) := by
    rw [show k = s.L-(j+2) by omega,op.mirror _ (by omega) (by omega)]
  have y : t.w (k+1) = s.w (j+1) := by
    rw [show k+1 = s.L-(j+1) by omega,op.mirror _ (by omega) (by omega)]
  have x : t.w (k+2) = s.w j := by
    rw [show k+2 = s.L-j by omega,op.mirror _ (by omega) (by omega)]
  have far : ∀ u ∈ ({s.w j,s.w (j+1),s.w (j+2)} : Set V),
      farFrom s.start.val.1 s.b t.b (2*R+3) u := by
    have mid (l : ℕ) (lo : j ≤ l) (up : l ≤ j+2) :
        farFrom s.start.val.1 s.b t.b (2*R+3) (s.w l) := by
      obtain ⟨a,b⟩ := central_distance s t op l (by omega) (by omega)
      exact ⟨by omega,by omega⟩
    intro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;> apply mid <;> omega
  obtain ⟨e,hse,left⟩ := s.steps j (by omega)
  obtain ⟨e',hte,right⟩ := t.steps k (by omega)
  have rt := t.rail
  rw [op.input,op.length] at rt
  rw [op.input] at right
  obtain ⟨_,_,m,m'⟩ := op.ends
  obtain ⟨p,p'⟩ := rates_at_edge loc s.rail rt (j := j) (k := k)
    (by omega) (by omega) left right m m' z y x far
  refine ⟨e,e',hse,hte,p,p',?_⟩
  rw [p,p']
  have hn := hq e'
  have hr := hq (reverseMove e')
  field_simp

end PhysicsLab.Repair
